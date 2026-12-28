import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
"""[Color-code adapter derived from verify_gross.py: only the derive import, CLI sector arguments and scope text differ.]"""
"""Full gross certificate acceptance: original Stim algebra plus every root."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import argparse,json,subprocess,tempfile,time
from production_algebra import need,BASE,PROD_CHECK
from color_algebra import derive
from verify_production import file_sha,validate_manifest

def verify(manifest_path,basis,cap,threads=8):
    need(1<=threads<=8,'thread limit');started=time.monotonic()
    matrix,order,claim,algebra=derive(basis,cap)
    path=Path(manifest_path).resolve();chunks=validate_manifest(json.loads(path.read_text()),claim)
    with tempfile.TemporaryDirectory(prefix='colour_checked_inputs_')as tmp:
        mat=Path(tmp)/'matrix.hl';of=Path(tmp)/'order';mat.write_bytes(matrix);of.write_bytes(order)
        def one(chunk):
            proof=path.parent/chunk['file'];need(file_sha(proof)==chunk['sha256'],'proof hash mismatch')
            p=subprocess.run([str(PROD_CHECK),str(mat),str(cap),str(of),str(chunk['root_position']),claim['claim_token'],str(proof)],capture_output=True,text=True,timeout=3500)
            need(p.returncode==0,'kernel rejection: '+p.stderr);r=json.loads(p.stdout)
            need(r.get('status')=='CHUNK_VERIFIED'and r.get('cap')==cap and r.get('root_position')==chunk['root_position']and r.get('root')==chunk['root']and r.get('nodes')==chunk['nodes'],'kernel result mismatch')
            return r
        with ThreadPoolExecutor(max_workers=threads)as pool:checks=list(pool.map(one,chunks))
    return {'status':'FULL_LOWER_BOUND_VERIFIED','sector':list(basis),'cap':cap,'distance_at_least':cap+1,
            'claim':claim,'algebra':algebra,'root_checks':checks,'nodes':sum(r['nodes']for r in checks),
            'compressed_bytes':sum((path.parent/c['file']).stat().st_size for c in chunks),'seconds':time.monotonic()-started,
            'checker_sha256':file_sha(PROD_CHECK),'scope':'Pinned Part-1 colour 6.6.6 memory circuit (T=d); fault locations are exactly the circuit\'s own noise channels (CX DEPOLARIZE2, idle DEPOLARIZE1, ancilla reset X/Z_ERROR, noisy ancilla M/MX, data DEPOLARIZE1 in the measurement slot; data preparation and final data readout ideal), unit cost per location; exact undecomposed DEM extraction, unit-cost CSS projection closure, exact column merging, trivial symmetry group: every merged column is a root.'}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('manifest');p.add_argument('--d',type=int,required=True);p.add_argument('--basis',choices=['Z','X'],required=True);p.add_argument('--A',required=True);p.add_argument('--cap',type=int,required=True);p.add_argument('--threads',type=int,default=8);p.add_argument('--out',required=True);a=p.parse_args()
    result=verify(a.manifest,(a.d,a.basis,tuple(map(int,a.A.split(',')))),a.cap,a.threads);Path(a.out).write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:v for k,v in result.items()if k not in ('root_checks','algebra','claim')}))
