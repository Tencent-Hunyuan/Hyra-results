"""Certificate-owned Strikis algebra/symmetry and orbit-root derivation.
No producer or probe code is imported. All checks are explicit (also under -O).
"""
from pathlib import Path
import hashlib,json,os
import numpy as np
BASE=Path(__file__).resolve().parents[1];REPO_ROOT=BASE.parent;P=BASE/'production';S=P/'source'
PROD_CHECK=Path(os.environ.get('FFDIST_PROD_CHECK',str(REPO_ROOT/'producers'/'bin'/'direct_stream_check')))
PROD_GEN=Path(os.environ.get('FFDIST_PROD_GEN',str(REPO_ROOT/'producers'/'bin'/'direct_stream_gen')))
EXPECTED={'errorX':'b13399fede37f0ed96f95f9e1bf649f0cb5b131798bf27e41c206d20c7bb3d08',
          'errorZ':'a1e2eff9693f10a17513fc5b2919398cbe24a74ce78293edde2520e59236f2d5'}
def need(ok,msg):
 if not ok:raise ValueError(msg)
def sha(data):return hashlib.sha256(data).hexdigest()
def binary(x):
 need(x.ndim==2 and np.isin(x,[0,1]).all(),'nonbinary matrix');return x.astype(np.uint8)
def rows_int(a):return [sum(int(v)<<j for j,v in enumerate(r))for r in a]
def pivots(rows):
 p={}
 for a in rows:
  while a:
   k=a.bit_length()-1
   if k not in p:p[k]=a;break
   a^=p[k]
 return p
def residue(a,p):
 for k in sorted(p,reverse=True):
  if a>>k&1:a^=p[k]
 return a
def permute(row,p):
 x=0
 while row:
  bit=row&-row;x|=1<<int(p[bit.bit_length()-1]);row^=bit
 return x
def product(a,b):return (a.astype(np.int64)@b.astype(np.int64)%2).astype(np.uint8)
def matrix_bytes(H,L):
 lines=[f'{H.shape[0]} {L.shape[0]} {H.shape[1]}']
 for j in range(H.shape[1]):
  ds=np.flatnonzero(H[:,j]).tolist();o=sum(int(L[k,j])<<k for k in range(L.shape[0]))
  lines.append(f'{o} {len(ds)} '+ ' '.join(map(str,ds)))
 return ('\n'.join(lines)+'\n').encode()
def orbit_system(n,permutations):
 keys=[-1]*n;roots=[]
 for j in range(n):
  if keys[j]>=0:continue
  k=len(roots);roots.append(j);keys[j]=k;stack=[j]
  while stack:
   x=stack.pop()
   for p in permutations:
    y=int(p[x])
    if keys[y]<0:keys[y]=k;stack.append(y)
 need(all(keys[int(p[j])]==keys[j] for p in permutations for j in range(n)),'orbit closure')
 need(all(roots[k]==min(j for j,v in enumerate(keys)if v==k)for k in range(len(roots))),'orbit representative')
 return keys,roots
def derive(sector,cap):
 need(sector in EXPECTED and 1<=cap<255,'invalid requested claim')
 source=(S/f'fig12_{sector}_reduced.npz').read_bytes();need(sha(source)==EXPECTED[sector],'unexpected frozen source hash')
 a=np.load(S/f'fig12_{sector}_reduced.npz',allow_pickle=False);H=binary(a['H']);L=binary(a['L'])
 need(H.shape==(72,360) and L.shape==(12,360),'unexpected dimensions')
 hi=rows_int(H);li=rows_int(L);hp=pivots(hi);hlp=pivots(hi+li)
 need(len(hp)==66 and len(hlp)==78,'wrong quotient rank')
 supports=[tuple(np.flatnonzero(H[:,j]).tolist())for j in range(360)];index={d:j for j,d in enumerate(supports)}
 need(len(index)==360,'ambiguous detector support')
 perms=[];shifts=[];logical_maps=[]
 quotient=[residue(v,hp)for v in li];lookup={0:0}
 for k,v in enumerate(quotient):lookup.update({x^v:m^(1<<k)for x,m in list(lookup.items())})
 need(len(lookup)==4096,'logical quotient dependence')
 for da in range(12):
  for db in range(6):
   dp=[((d//6+da)%12)*6+(d%6+db)%6 for d in range(72)]
   moved=[tuple(sorted(dp[d]for d in ds))for ds in supports]
   if any(ds not in index for ds in moved):continue
   cp=[index[ds]for ds in moved]
   need(sorted(cp)==list(range(360)),'not a column permutation')
   need(all(tuple(sorted(dp[d]for d in supports[j]))==supports[cp[j]]for j in range(360)),'H action')
   transformed=[permute(v,cp)for v in li]
   if any(residue(v,hlp)for v in transformed):continue
   A=[lookup[residue(v,hp)]for v in transformed]
   need(len(pivots(A))==12,'noninvertible logical map')
   shifts.append((da,db));perms.append(cp);logical_maps.append(A)
 group={s:i for i,s in enumerate(shifts)}
 need((0,0)in group,'missing identity')
 for i,(a0,b0) in enumerate(shifts):
  for j,(a1,b1) in enumerate(shifts):
   k=group.get(((a0+a1)%12,(b0+b1)%6));need(k is not None,'group not closed')
   need(all(perms[i][perms[j][c]]==perms[k][c]for c in range(360)),'group action composition')
 keys,roots=orbit_system(360,perms)
 mat=matrix_bytes(H,L);order=(f'360 {len(roots)}\n'+' '.join(map(str,keys))+'\n'+' '.join(map(str,roots))+'\n').encode()
 claim={'format':'circuit-distance-root/2','sector':sector,'cap':cap,'source_sha256':EXPECTED[sector],
        'matrix_sha256':sha(mat),'order_sha256':sha(order),'symmetry_order':len(perms),'roots':roots}
 token=sha(json.dumps(claim,sort_keys=True,separators=(',',':')).encode());claim['claim_token']=token
 evidence={'shifts':shifts,'logical_map_rows':logical_maps,'keys':keys,'roots':roots,'column_permutations':perms}
 return mat,order,claim,evidence

SOURCE_HASHES={'candidate_errorX_to_errorZ_equivalence.npz': 'cc120efc8803e7fdd445fdce8e7ba379be5e47a02457cb741d96882a065df998', 'code.npz': '0720200df1d20f6478ce8ab40f4cf6f0e69d96bc21affb873a24a2cb91da018a', 'fig12_errorX_literal.npz': '04ac87e8db102ae8773a4fd10539524b36f3569068d59e06e950e410f07f720b', 'fig12_errorX_reduced.npz': 'b13399fede37f0ed96f95f9e1bf649f0cb5b131798bf27e41c206d20c7bb3d08', 'fig12_errorZ_literal.npz': '8292ee282ae7bad6880d16b59f2787603007c13bedaa65e4498065b8be5267aa', 'fig12_errorZ_reduced.npz': 'a1e2eff9693f10a17513fc5b2919398cbe24a74ce78293edde2520e59236f2d5', 'schedule.json': '30e6e1216b79f42897aabc44c91c0a400b8b7d57925f52c1ef17463f40f492f1'}
def check_extended_algebra():
 for name,digest in SOURCE_HASHES.items():need(sha((S/name).read_bytes())==digest,'unexpected algebra source hash: '+name)
 code=np.load(S/'code.npz',allow_pickle=False);schedule=json.loads((S/'schedule.json').read_text());results=[]
 layers=[set()for _ in range(8)]
 for c in schedule['checks']:
  positions=[(int(t)-int(c['prep']))%8 for t in c['times']]
  need(sorted(positions)==list(range(1,7)) and (int(c['measure'])-int(c['prep']))%8==7,'check timing')
  need([q for _,q in sorted(zip(positions,c['support']))]==c['order'],'CNOT order mismatch')
  for t,q in zip(c['times'],c['support']):
   phase=t%8;need(q not in layers[phase] and c['ancilla'] not in layers[phase],'colliding CNOT layer')
   layers[phase].update([q,c['ancilla']])
 for sector in EXPECTED:
  error=sector[-1];other='z'if error=='X'else'x';a=np.load(S/f'fig12_{sector}_reduced.npz',allow_pickle=False);lit=np.load(S/f'fig12_{sector}_literal.npz',allow_pickle=False)
  H0=binary(code['H'+other]);L0=binary(code['L'+other]);st=binary(code['H'+error.lower()]);Q=np.vstack([H0,L0]);R=np.zeros((144,504),np.uint8);R[:,:144]=np.eye(144,dtype=np.uint8)
  checks=sorted((c for c in schedule['checks']if c['kind']==error),key=lambda c:c['index'])
  need(len(checks)==72,'missing check')
  for j,c in enumerate(checks):
   need(c['index']==j and set(c['order'])==set(np.flatnonzero(st[j])),'check support')
   for size in range(1,6):R[c['order'][-size:],144+5*j+size-1]=1
  need(np.array_equal(R,lit['R']),'wrong literal residuals')
  need(np.array_equal(product(H0,R),lit['H'])and np.array_equal(product(L0,R),lit['L']),'wrong extended product')
  keep=a['reduced_to_literal'];back=a['literal_to_reduced']
  need(keep.shape==(360,)and len(set(map(int,keep)))==360 and min(keep)>=0 and max(keep)<504,'invalid keep')
  need(back.shape==(504,)and min(back)>=0 and max(back)<360,'invalid merging map')
  for name in ('H','L'):
   need(np.array_equal(lit[name][:,keep],a[name])and np.array_equal(a[name][:,back],lit[name]),'merge mismatch')
  need(len(pivots(rows_int(st)))==66 and len(pivots(rows_int(Q)))==78 and not product(Q,st.T).any(),'wrong stabilizer quotient')
  classes={tuple(c)for c in np.vstack([a['H'],a['L']]).T};classes.add((0,)*84);patterns=0
  def local(ds):
   nonlocal patterns
   v=np.zeros(144,np.uint8);v[list(ds)]=1;need(tuple(product(Q,v[:,None])[:,0])in classes,'fault needs more than one column');patterns+=1
  for c in schedule['checks']:
   order=c['order']
   for gate in range(6):
    for anc in (0,1):
     for data in (0,1):
      ds=set(order[gate+1:])if anc and c['kind']==error else set()
      if data:ds.symmetric_difference_update([order[gate]])
      local(ds)
   for cut in range(7):local(set(order[cut:])if c['kind']==error else set())
  for q in range(144):local({q})
  local(set());results.append({'sector':sector,'local_unit_fault_patterns':patterns,'extended_merge_checked':True})
 x=np.load(S/'fig12_errorX_reduced.npz',allow_pickle=False);z=np.load(S/'fig12_errorZ_reduced.npz',allow_pickle=False);e=np.load(S/'candidate_errorX_to_errorZ_equivalence.npz',allow_pickle=False)
 cp=e['column_permutation'];rp=e['H_row_permutation'];A=binary(e['L_from_L']);D=binary(e['L_from_H'])
 need(sorted(map(int,cp))==list(range(360))and sorted(map(int,rp))==list(range(72)),'bad sector permutations')
 need(np.array_equal(z['H'][:,cp],x['H'][rp])and np.array_equal(z['L'][:,cp],product(D,x['H'])^product(A,x['L']))and len(pivots(rows_int(A)))==12,'bad sector logical transport')
 return {'sectors':results,'X_Z_equivalence':True,'scope':'Static matrix/unit-fault/schedule algebra checked. Finite-circuit transfer is separately checked by dem_algebra.py.'}
if __name__=='__main__':
 print(json.dumps(check_extended_algebra(),indent=2))
 for sector in EXPECTED:
  mat,order,claim,evidence=derive(sector,10)
  (P/'inputs'/f'{sector}.hl').write_bytes(mat);(P/'inputs'/f'{sector}.order').write_bytes(order)
  (P/'inputs'/f'{sector}.claim.json').write_text(json.dumps(claim,indent=2)+'\n');(P/'inputs'/f'{sector}.symmetry.json').write_text(json.dumps(evidence,separators=(',',':'))+'\n')
  print(json.dumps(claim))
