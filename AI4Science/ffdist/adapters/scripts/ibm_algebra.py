"""Checker-owned pinned IBM extraction, CSS closure, symmetry and roots.
Imports no probe, reconstruction, or archived review extractor. Original detector
order is retained; only projected columns are canonically sorted/merged.
"""
from collections import Counter
import json
import stim
from production_algebra import S,P,need,sha,pivots,residue,permute,orbit_system
from dem_algebra import columns
from gross_algebra import circuit_keys
CONFIG={
 '90Z':(15,3,'9a2753a46c165cb9add421d8f9c6a92ad4b17597894d957b585a7bb75b2c8412'),
 '90X':(15,3,'4e37183628a7e4ed9d39aa565986c745c013a2afcafb5f392239f2163ad88418'),
 '108Z':(9,6,'03058828eadd72b50ab303644b5ffb552f8f7ae3374492efa8e915aeda960e76'),
 '108X':(9,6,'5bb7ef5001268e57b8dfdda203d814a2fdf76c9bee23061385eed44309c9e056')}
def source_path(case):return S/f'ibm{case[:-1]}_mem{case[-1]}_T10.stim'

def derive(case,cap):
    need(case in CONFIG and 1<=cap<255,'invalid IBM claim')
    l,m,digest=CONFIG[case];block_size=l*m;basis=case[-1];no=8
    source=source_path(case);need(sha(source.read_bytes())==digest,'IBM circuit hash')
    circuit=stim.Circuit.from_file(source);need(circuit.num_observables==no,'IBM observable count')
    keys,kinds,noise=circuit_keys(circuit);mb='M'if basis=='Z'else'MX'
    kept=[i for i,nm in enumerate(kinds)if nm==mb];remap={old:new for new,old in enumerate(kept)}
    full=columns(circuit);pure=set();projection=set()
    for ds,logical in full:
        need(logical<(1<<no),'IBM logical mask')
        projected=tuple(remap[d]for d in ds if d in remap)
        if projected or logical:projection.add((projected,logical))
        if len(projected)==len(ds)and(projected or logical):pure.add((projected,logical))
    need(pure==projection,'IBM CSS unit projection closure')
    cols=sorted(projection);nd=len(kept);nc=len(cols)
    need((nd,nc)==(11*block_size,102*block_size),'IBM dimensions')
    H=[0]*nd;L=[0]*no
    lines=[f'{nd} {no} {nc}']
    for j,(ds,logical)in enumerate(cols):
        for d in ds:H[d]|=1<<j
        for k in range(no):
            if logical>>k&1:L[k]|=1<<j
        lines.append(f'{logical} {len(ds)} '+' '.join(map(str,ds)))
    hp=pivots(H);hlp=pivots(H+L);need(len(hlp)-len(hp)==no,'logical quotient rank')
    by_support={ds:i for i,(ds,l)in enumerate(cols)};need(len(by_support)==nc,'ambiguous detector support')
    memkeys=[keys[i]for i in kept];key_index={k:i for i,k in enumerate(memkeys)}
    quotients=[residue(x,hp)for x in L];lookup={0:0}
    for k,v in enumerate(quotients):lookup.update({x^v:m^(1<<k)for x,m in list(lookup.items())})
    need(len(lookup)==1<<no,'dependent logical quotient')
    generators=[];maps=[]
    for da,db,period in [(1,0,l),(0,1,m)]:
        def translate(q):
            block,v=divmod(q,block_size);a,b=divmod(v,m)
            return block_size*block+((a+da)%l)*m+(b+db)%m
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
        need(len(pivots(logical_map))==no,'logical quotient action not invertible')
        power=list(range(nc))
        for _ in range(period):power=[cp[j]for j in power]
        need(power==list(range(nc)),'wrong generator period')
        generators.append(cp);maps.append(logical_map)
    g,h=generators;need(all(g[h[j]]==h[g[j]]for j in range(nc)),'translations do not commute')
    # Commuting generators have at most l*m elements. The orbit of one
    # column has l*m distinct images, proving the action is faithful.
    images=set();x=0
    for a in range(l):
        y=x
        for b in range(m):images.add(y);y=h[y]
        x=g[x]
    need(len(images)==block_size,'unfaithful group action')
    orderkeys,roots=orbit_system(nc,generators);need(len(roots)==102,'IBM orbit count')
    matrix=('\n'.join(lines)+'\n').encode()
    order=(f'{nc} {len(roots)}\n'+' '.join(map(str,orderkeys))+'\n'+' '.join(map(str,roots))+'\n').encode()
    claim={'format':'circuit-distance-root/2','sector':'ibm'+case[:-1]+'_mem'+basis,'rounds':10,'cap':cap,
           'source_sha256':digest,'matrix_sha256':sha(matrix),'order_sha256':sha(order),'symmetry_order':block_size,'roots':roots}
    claim['claim_token']=sha(json.dumps(claim,sort_keys=True,separators=(',',':')).encode())
    evidence={'case':case,'basis':basis,'n':2*block_size,'rounds':10,'full_columns':len(full),'memory_detectors':nd,'projected_merged_columns':nc,
              'CSS_unit_projection_closure':True,'rank_H':len(hp),'rank_HL':len(hlp),'group_order':block_size,
              'orbit_count':len(roots),'generator_column_permutations':generators,'logical_maps':maps,
              'stim_version':stim.__version__,**noise}
    return matrix,order,claim,evidence
if __name__=='__main__':
    for case in CONFIG:
        matrix,order,claim,evidence=derive(case,7)
        for suffix,data in [('hl',matrix),('order',order)]: (P/'inputs'/f'ibm{case}_cap7.{suffix}').write_bytes(data)
        (P/'inputs'/f'ibm{case}_cap7.claim.json').write_text(json.dumps(claim,indent=2)+'\n')
        (P/'results'/f'ibm{case}_algebra.json').write_text(json.dumps(evidence,indent=2)+'\n')
        print(json.dumps({k:v for k,v in evidence.items()if k!='generator_column_permutations'}),flush=True)
