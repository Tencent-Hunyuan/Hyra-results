"""Independent finite-circuit unit-cost map; trusts Stim's exact Pauli DEM extraction.
No producer/probe/reconstruction imports. All full DEM columns are checked, so
CSS projection is not required for the lower-bound transfer.
"""
from collections import Counter
import json
import numpy as np
import stim
from production_algebra import S,need,sha,binary,rows_int
CIRCUITS={'Z':'be9e317f47e275e62562df613d8e3d38ae082f11c1674764a368f4585b6d9042',
          'X':'5a7f0730adea574874fca31202e6ae2ff4e686e5790f9a52c09a1dfaf1ded3e0'}
def columns(circuit):
    out=set()
    dem=circuit.detector_error_model(decompose_errors=False,flatten_loops=True,
                                    approximate_disjoint_errors=False)
    for instruction in dem.flattened():
        if instruction.type!='error':continue
        need(len(instruction.args_copy())==1 and instruction.args_copy()[0]>0,'bad error probability')
        ds=set();logical=0
        for target in instruction.targets_copy():
            if target.is_relative_detector_id():
                if target.val in ds:ds.remove(target.val)
                else:ds.add(target.val)
            elif target.is_logical_observable_id():logical^=1<<target.val
            else:raise ValueError('decomposed/unsupported DEM target')
        if ds or logical:out.add((tuple(sorted(ds)),logical))
    return sorted(out)
def span_witnesses(detector_rows,check_rows):
    piv={}
    for i,row in enumerate(detector_rows):
        witness=1<<i
        while row:
            k=row.bit_length()-1
            if k not in piv:piv[k]=(row,witness);break
            a,b=piv[k];row^=a;witness^=b
    witnesses=[]
    for row in check_rows:
        remaining=row;witness=0
        while remaining:
            k=remaining.bit_length()-1
            need(k in piv,'terminal check not in memory-detector span')
            a,b=piv[k];remaining^=a;witness^=b
        # Recompute equality independently of elimination state.
        reconstructed=0
        for i,a in enumerate(detector_rows):
            if witness>>i&1:reconstructed^=a
        need(reconstructed==row,'invalid span witness')
        witnesses.append(hex(witness))
    return len(piv),witnesses

def check_circuit(basis):
    path=S/f'fig12_mem{basis}_T12_p0.001.stim'
    need(sha(path.read_bytes())==CIRCUITS[basis],'unexpected frozen circuit hash')
    circuit=stim.Circuit.from_file(path);flat=circuit.flattened()
    need(circuit.num_observables==12,'observable count')
    code=np.load(S/'code.npz',allow_pickle=False)
    H=binary(code['H'+basis.lower()]);L=binary(code['L'+basis.lower()])
    sector='errorX'if basis=='Z'else'errorZ'
    reduced=np.load(S/f'fig12_{sector}_reduced.npz',allow_pickle=False)
    classes={sum(int(v)<<i for i,v in enumerate(col)) for col in np.vstack([reduced['H'],reduced['L']]).T}
    need(len(classes)==360 and 0 not in classes,'reduced class set')
    records=[];detector_kinds=[];obs=[set()for _ in range(12)];noise=Counter();last_measurement=None
    for index,ins in enumerate(flat):
        name=ins.name;targets=ins.targets_copy()
        if name in ('M','MX'):
            need(not ins.gate_args_copy(),'unexpected measurement channel')
            records.extend((name,t.value)for t in targets);last_measurement=index
        elif name=='DETECTOR':
            need(all(t.is_measurement_record_target for t in targets),'non-record detector')
            kinds={records[len(records)+t.value][0]for t in targets}
            need(len(kinds)==1,'mixed detector basis');detector_kinds.append(next(iter(kinds)))
        elif name=='OBSERVABLE_INCLUDE':
            label=int(ins.gate_args_copy()[0]);need(0<=label<12,'bad observable label')
            for t in targets:
                need(t.is_measurement_record_target,'non-record observable');r=len(records)+t.value
                if r in obs[label]:obs[label].remove(r)
                else:obs[label].add(r)
        elif name in ('DEPOLARIZE1','DEPOLARIZE2','X_ERROR','Z_ERROR'):
            args=ins.gate_args_copy();need(args==[0.001],'unexpected noise strength')
            need(all(t.is_qubit_target for t in targets),'bad noise target')
            if name=='DEPOLARIZE2':need(len(targets)%2==0,'unpaired depolarization')
            noise[name]+=len(targets)//(2 if name=='DEPOLARIZE2'else 1)
        else:need(name in ('R','RX','CX','I','TICK'),'unsupported circuit instruction: '+name)
    need(len(records)==circuit.num_measurements and len(detector_kinds)==circuit.num_detectors,'record/detector count')
    mb='M'if basis=='Z'else'MX';N=len(records)
    need(records[-144:]==[(mb,q)for q in range(144)],'terminal data order')
    need(all(ins.name in ('DETECTOR','OBSERVABLE_INCLUDE')for ins in list(flat)[last_measurement+1:]),'gates after terminal readout')
    for i,row in enumerate(L):need(obs[i]=={N-144+int(q)for q in np.flatnonzero(row)},'logical readout differs from reduced L')
    augmented=circuit.copy()
    for i,row in enumerate(H):augmented.append('OBSERVABLE_INCLUDE',[stim.target_rec(int(q)-144)for q in np.flatnonzero(row)],12+i)
    full=columns(augmented);original=set(columns(circuit));projected_original={(d,o&4095)for d,o in full}-{((),0)}
    need(projected_original==original,'augmentation changes original DEM signatures')
    memory=[i for i,k in enumerate(detector_kinds)if k==mb];memset=set(memory);positions={d:i for i,d in enumerate(memory)}
    D=[0]*len(memory);checks=[0]*72;observed=set();pure=set();projection=set();by_original={}
    for col,(ds,ob)in enumerate(full):
        syndrome=ob>>12;logical=ob&4095;klass=syndrome|(logical<<72)
        need(syndrome.bit_length()<=72,'augmented observable range')
        need(klass==0 or klass in classes,'single DEM column needs multiple reduced columns')
        if klass:observed.add(klass)
        old=(ds,logical)
        need(old not in by_original or by_original[old]==klass,'merge loses class identity');by_original[old]=klass
        bit=1<<col
        for d in ds:
            if d in positions:D[positions[d]]|=bit
        for i in range(72):
            if syndrome>>i&1:checks[i]|=bit
        projected=(tuple(d for d in ds if d in memset),logical)
        if projected!=((),0):projection.add(projected)
        if all(d in memset for d in ds) and (ds or logical):pure.add((ds,logical))
    need(observed==classes,'DEM/reduced nonzero class sets differ')
    need(pure==projection,'CSS projection closure fails')
    rank,witnesses=span_witnesses(D,checks)
    return {'basis':basis,'sector':sector,'rounds':12,'circuit_sha256':CIRCUITS[basis],
            'stim_version':stim.__version__,'all_augmented_DEM_columns':len(full),'original_DEM_columns':len(original),
            'elementary_noise_outcomes':sum(n*(15 if op=='DEPOLARIZE2'else 3 if op=='DEPOLARIZE1'else 1)for op,n in noise.items()),
            'noise_locations':dict(noise),'memory_detectors':len(memory),'memory_detector_rank':rank,
            'nonzero_classes':len(observed),'pure_projected_columns':len(pure),'CSS_projection_closure':True,
            'merging_preserves_class':True,'all_columns_unit_cost_map':True,'terminal_checks_in_memory_detector_span':True,
            'memory_detector_ids':memory,'span_witness_rows_hex':witnesses}
def check_dem_algebra():return {'circuits':[check_circuit(b)for b in 'ZX'],
    'scope':'Both frozen finite T12 noisy Stim memories; includes initialization, idle, CNOT, ancilla measurement/reset, and noisy final readout. Every full DEM column maps to zero/one reduced column; terminal checks lie in memory-detector span. No temporal theorem is used.'}
if __name__=='__main__':print(json.dumps(check_dem_algebra(),indent=2))
