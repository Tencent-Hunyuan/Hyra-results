import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
"""[Color-code algebra derived from gross_algebra.py: circuit_keys() is byte-identical; derive() differs only in (a) the pinned
source (a Part-1 colour circuit, its sha checked against the frozen Part-1 manifest, whose own sha is pinned below),
(b) k = 1 observable, (c) dimensions/ranks derived from the code (nd = F*(T+1); rank(H+L) = rank(H)+1) instead of
hard-coded gross values, (d) NO symmetry: the trivial group, so every merged column is its own orbit root.]
Checker-owned ORIGINAL Relay extraction, CSS closure, symmetry and roots.
Imports no probe, reconstruction, or archived review extractor. Original detector
order is retained; only projected columns are canonically sorted/merged.
"""
from collections import Counter
import json
import stim
from production_algebra import S,P,need,sha,pivots,residue,permute,orbit_system
from dem_algebra import columns
import tarfile
from pathlib import Path
FAM=Path(__file__).resolve().parents[1]/'production'/'colour_family'
MANIFEST_SHA={7:'c196f3b6ee8d722e912c21547ed1de5c63291e1a21f84cbdfd3a6386f604e403',
              9:'6b15a12986dcc315a1e35e0cd8ed56722705efe3bdffb43a3bddf4438ecf9f45',
              5:'5b78a263004cb080e4c275f3eb6aeec526570a235cc84b117d627c8659294a6b'}
FACES={7:18,9:30,5:9}
def pinned_source(d,basis,A):
    man=(FAM/'circuits'/f'manifest_d{d}.jsonl').read_bytes();need(sha(man)==MANIFEST_SHA[d],'Part-1 manifest hash')
    recs=[json.loads(l)for l in man.decode().splitlines()]
    rec=[r for r in recs if r['basis']==basis and r['A']==list(A)];need(len(rec)==1,'schedule not in the family manifest')
    rec=rec[0];need(rec['T']==d and rec['d']==d and rec['n_obs']==1 and rec['n_det']==rec['n_det_expected'] and rec['dem_deterministic']and rec['shots_all_zero'],'manifest record')
    with tarfile.open(FAM/'circuits'/f'circuits_d{d}_{basis}.tar.gz')as tf:data=tf.extractfile(rec['file']).read()
    need(sha(data)==rec['sha256'],'colour circuit hash');return data,rec

def circuit_keys(circuit):
    records=[];seen=Counter();keys=[];kinds=[];outcomes=0;noise=Counter()
    for ins in circuit.flattened():
        name=ins.name;targets=ins.targets_copy();args=ins.gate_args_copy()
        if name in ('M','MX'):
            if args:
                need(len(args)==1 and args[0]==0.001,'unexpected measurement noise')
                outcomes+=len(targets);noise[name+'(p)']+=len(targets)
            for t in targets:
                need(t.is_qubit_target,'nonqubit measurement')
                records.append((t.value,seen[t.value],name));seen[t.value]+=1
        elif name=='DETECTOR':
            terms=set()
            for t in targets:
                need(t.is_measurement_record_target,'nonrecord detector')
                i=len(records)+t.value;need(0<=i<len(records),'bad detector reference')
                term=records[i]
                if term in terms:terms.remove(term)
                else:terms.add(term)
            basis={nm for q,k,nm in terms};need(len(basis)==1,'mixed/empty detector')
            kinds.append(next(iter(basis)));keys.append(frozenset((q,k)for q,k,nm in terms))
        elif name in ('DEPOLARIZE1','DEPOLARIZE2','X_ERROR','Z_ERROR'):
            need(args==[0.001] and all(t.is_qubit_target for t in targets),'noise alphabet')
            arity=2 if name=='DEPOLARIZE2'else 1;need(len(targets)%arity==0,'unpaired channel')
            count=len(targets)//arity;noise[name]+=count
            outcomes+=count*(15 if name=='DEPOLARIZE2'else 3 if name=='DEPOLARIZE1'else 1)
        else:need(name in ('R','RX','CX','I','TICK','OBSERVABLE_INCLUDE','QUBIT_COORDS','SHIFT_COORDS'),'unsupported gate: '+name)
    need(len(records)==circuit.num_measurements and len(keys)==circuit.num_detectors and len(set(keys))==len(keys),'record/key count')
    return keys,kinds,{'elementary_noise_outcomes':outcomes,'noise_locations':dict(noise)}

def derive(sector,cap):
    d,basis,A=sector;d=int(d);A=tuple(int(t)for t in A)
    need(d in MANIFEST_SHA and basis in ('Z','X') and 1<=cap<255,'invalid colour claim')
    data,rec=pinned_source(d,basis,A);T=d;F=FACES[d]
    circuit=stim.Circuit(data.decode());need(circuit.num_observables==1,'colour observable count')
    keys,kinds,noise=circuit_keys(circuit);mb='M'if basis=='Z'else'MX'
    kept=[i for i,nm in enumerate(kinds)if nm==mb];remap={old:new for new,old in enumerate(kept)}
    full=columns(circuit);pure=set();projection=set()
    for ds,logical in full:
        need(logical<2,'colour logical mask')
        projected=tuple(remap[d_]for d_ in ds if d_ in remap)
        if projected or logical:projection.add((projected,logical))
        if len(projected)==len(ds)and(projected or logical):pure.add((projected,logical))
    need(pure==projection,'colour CSS unit projection closure')
    cols=sorted(projection);nd=len(kept);nc=len(cols)
    need(nd==F*(T+1),'colour memory detector count')
    H=[0]*nd;L=[0]
    lines=[f'{nd} 1 {nc}']
    for j,(ds,logical)in enumerate(cols):
        for d_ in ds:H[d_]|=1<<j
        if logical&1:L[0]|=1<<j
        lines.append(f'{logical} {len(ds)} '+' '.join(map(str,ds)))
    hp=pivots(H);hlp=pivots(H+L);need(len(hlp)==len(hp)+1,'observable not independent of detectors')
    by_support={ds:i for i,(ds,l)in enumerate(cols)};need(len(by_support)==nc,'ambiguous detector support')
    orderkeys,roots=orbit_system(nc,[]);need(roots==list(range(nc)),'trivial group roots')
    matrix=('\n'.join(lines)+'\n').encode()
    order=(f'{nc} {len(roots)}\n'+' '.join(map(str,orderkeys))+'\n'+' '.join(map(str,roots))+'\n').encode()
    label='colour_d%d_mem%s_%s'%(d,basis,''.join(map(str,A)))
    claim={'format':'circuit-distance-root/2','sector':label,'rounds':T,'cap':cap,
           'source_sha256':rec['sha256'],'matrix_sha256':sha(matrix),'order_sha256':sha(order),'symmetry_order':1,'roots':roots}
    claim['claim_token']=sha(json.dumps(claim,sort_keys=True,separators=(',',':')).encode())
    evidence={'basis':basis,'d':d,'A':list(A),'full_columns':len(full),'memory_detectors':nd,'projected_merged_columns':nc,
              'CSS_unit_projection_closure':True,'rank_H':len(hp),'rank_HL':len(hlp),'group_order':1,
              'orbit_count':len(roots),'stim_version':stim.__version__,**noise}
    return matrix,order,claim,evidence
