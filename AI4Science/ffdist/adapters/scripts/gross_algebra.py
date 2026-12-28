"""Checker-owned ORIGINAL Relay extraction, CSS closure, symmetry and roots.
Imports no probe, reconstruction, or archived review extractor. Original detector
order is retained; only projected columns are canonically sorted/merged.
"""
from collections import Counter
import json
import stim
from production_algebra import S,P,need,sha,pivots,residue,permute,orbit_system
from dem_algebra import columns
HASHES={'Z':'97ed68e3859e10ebdfd0a13c5c6abd623084ee1bd11d88287af6a67abfdd24f2',
        'X':'a354a0bff24ac02d0f37bc63f28072063da2592c6115d8b900728b4789d0c06b'}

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

def derive(basis,cap):
    need(basis in HASHES and 1<=cap<255,'invalid gross claim')
    source=S/f'gross_mem{basis}_T12.stim';need(sha(source.read_bytes())==HASHES[basis],'gross circuit hash')
    circuit=stim.Circuit.from_file(source);need(circuit.num_observables==12,'gross observable count')
    keys,kinds,noise=circuit_keys(circuit);mb='M'if basis=='Z'else'MX'
    kept=[i for i,nm in enumerate(kinds)if nm==mb];remap={old:new for new,old in enumerate(kept)}
    full=columns(circuit);pure=set();projection=set()
    for ds,logical in full:
        need(logical<4096,'gross logical mask')
        projected=tuple(remap[d]for d in ds if d in remap)
        if projected or logical:projection.add((projected,logical))
        if len(projected)==len(ds)and(projected or logical):pure.add((projected,logical))
    need(pure==projection,'gross CSS unit projection closure')
    cols=sorted(projection);nd=len(kept);nc=len(cols)
    need((nd,nc)==(936,8784),'gross dimensions')
    H=[0]*nd;L=[0]*12
    lines=[f'{nd} 12 {nc}']
    for j,(ds,logical)in enumerate(cols):
        for d in ds:H[d]|=1<<j
        for k in range(12):
            if logical>>k&1:L[k]|=1<<j
        lines.append(f'{logical} {len(ds)} '+' '.join(map(str,ds)))
    hp=pivots(H);hlp=pivots(H+L);need((len(hp),len(hlp))==(930,942),'gross ranks')
    by_support={ds:i for i,(ds,l)in enumerate(cols)};need(len(by_support)==nc,'ambiguous detector support')
    memkeys=[keys[i]for i in kept];key_index={k:i for i,k in enumerate(memkeys)}
    quotients=[residue(x,hp)for x in L];lookup={0:0}
    for k,v in enumerate(quotients):lookup.update({x^v:m^(1<<k)for x,m in list(lookup.items())})
    need(len(lookup)==4096,'dependent logical quotient')
    generators=[];maps=[]
    for da,db,period in [(1,0,12),(0,1,6)]:
        def translate(q):
            block,v=divmod(q,72);a,b=divmod(v,6)
            return 72*block+((a+da)%12)*6+(b+db)%6
        movedkeys=[frozenset((translate(q),t)for q,t in key)for key in memkeys]
        need(all(k in key_index for k in movedkeys),'translated detector missing')
        dp=[key_index[k]for k in movedkeys];need(sorted(dp)==list(range(nd)),'detector action not bijective')
        moved=[tuple(sorted(dp[d]for d in ds))for ds,l in cols]
        need(all(ds in by_support for ds in moved),'translated column missing')
        cp=[by_support[ds]for ds in moved];need(sorted(cp)==list(range(nc)),'column action not bijective')
        need(all(moved[j]==cols[cp[j]][0]for j in range(nc)),'H action')
        transformed=[permute(row,cp)for row in L]
        need(all(residue(row,hlp)==0 for row in transformed),'logical rowspace action')
        logical_map=[lookup[residue(row,hp)]for row in transformed]
        need(len(pivots(logical_map))==12,'logical quotient action not invertible')
        power=list(range(nc))
        for _ in range(period):power=[cp[j]for j in power]
        need(power==list(range(nc)),'wrong generator period')
        generators.append(cp);maps.append(logical_map)
    g,h=generators;need(all(g[h[j]]==h[g[j]]for j in range(nc)),'translations do not commute')
    # Commuting generators with these periods give at most72 group elements;
    # distinct images of one column exhibit at least72, hence exactly72.
    images=set();x=0
    for a in range(12):
        y=x
        for b in range(6):images.add(y);y=h[y]
        x=g[x]
    need(len(images)==72,'unfaithful group action')
    orderkeys,roots=orbit_system(nc,generators);need(len(roots)==122,'gross orbit count')
    matrix=('\n'.join(lines)+'\n').encode()
    order=(f'{nc} {len(roots)}\n'+' '.join(map(str,orderkeys))+'\n'+' '.join(map(str,roots))+'\n').encode()
    claim={'format':'circuit-distance-root/2','sector':'gross_mem'+basis,'rounds':12,'cap':cap,
           'source_sha256':HASHES[basis],'matrix_sha256':sha(matrix),'order_sha256':sha(order),'symmetry_order':72,'roots':roots}
    claim['claim_token']=sha(json.dumps(claim,sort_keys=True,separators=(',',':')).encode())
    evidence={'basis':basis,'full_columns':len(full),'memory_detectors':nd,'projected_merged_columns':nc,
              'CSS_unit_projection_closure':True,'rank_H':len(hp),'rank_HL':len(hlp),'group_order':72,
              'orbit_count':len(roots),'generator_column_permutations':generators,'logical_maps':maps,
              'stim_version':stim.__version__,**noise}
    return matrix,order,claim,evidence
if __name__=='__main__':
    for basis in 'ZX':
        matrix,order,claim,evidence=derive(basis,9)
        for suffix,data in [('hl',matrix),('order',order)]: (P/'inputs'/f'gross_mem{basis}_cap9.{suffix}').write_bytes(data)
        (P/'inputs'/f'gross_mem{basis}_cap9.claim.json').write_text(json.dumps(claim,indent=2)+'\n')
        (P/'results'/f'gross_mem{basis}_algebra.json').write_text(json.dumps(evidence,indent=2)+'\n')
        print(json.dumps({k:v for k,v in evidence.items()if k!='generator_column_permutations'}),flush=True)
