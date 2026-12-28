"""Build and independently replay the exact JSP-001047 import graph, in order."""
import argparse,hashlib,os,subprocess as sp,sys
from pathlib import Path
here=Path(__file__).resolve().parent
os.chdir(here)
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def run(cmd,**kw):
    print(' '.join(str(x) for x in cmd),flush=True)
    sp.run(cmd,check=True,**kw)
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--sources-only',action='store_true',help='check every file against the SHA256 manifest, without compiling')
    ap.add_argument('--resume',action='store_true',help='resume the same build, checking the artifact hashes')
    ap.add_argument('--memory',type=int,default=9600)
    a=ap.parse_args()
    rows=[l.split('\t') for l in Path('sources.tsv').read_text().splitlines()]
    mods=set()
    for n,sha,origin in rows:
        f=Path('src',n.replace('.','/')+'.lean')
        if n in mods or digest(f)!=sha:raise ValueError(f)
        mods.add(n)
    print('Source hashes verified:',len(rows),flush=True)
    if a.sources_only:return
    version=sp.check_output(['lean','--version'],text=True).strip()
    if '4.34.1' not in version or '5045d0056413' not in version:raise RuntimeError(version)
    dest=here/'build'
    if dest.exists() and not a.resume:raise RuntimeError('Use --resume or a new directory')
    dest.mkdir(exist_ok=True)
    base=os.environ['LEAN_PATH']
    for d in base.split(os.pathsep):
        if any((Path(d)/s).exists() for s in ('OAI','Bridge','AbsoluteHodge')):
            raise ValueError('Remove other project libraries from LEAN_PATH')
    os.environ.update(LEAN_PATH=str(dest)+os.pathsep+base,LEAN_NUM_THREADS='1')
    state=dest/'verified.tsv'
    fingerprint=hashlib.sha256((version+base+digest(Path('sources.tsv'))+digest(Path('CheckNew.lean'))).encode()).hexdigest()
    if not state.exists():state.write_text(fingerprint+'\n')
    signature,*past=state.read_text().splitlines()
    if signature!=fingerprint or len(past)>len(rows):raise ValueError('Build inputs changed')
    lean=['lean','-j1','-s65536','-M'+str(a.memory)]
    for i,(n,sha,origin) in enumerate(rows):
        path=n.replace('.','/')
        obj=dest/(path+'.olean')
        def stamp():
            if not obj.is_file():raise ValueError(n)
            return '\t'.join([n]+[digest(dest/(path+e)) if (dest/(path+e)).exists() else '-' for e in ['.olean','.olean.server','.olean.private','.ir']])
        if i<len(past):
            if stamp()!=past[i]:raise ValueError(n)
            continue
        print(f'[{i+1}/{len(rows)}] {n}',flush=True)
        obj.parent.mkdir(exist_ok=True,parents=True)
        run(lean+['-DautoImplicit=false','-DElab.async=false','-R','src','-o',obj,Path('src',path+'.lean')])
        run(lean+['--run','CheckNew.lean',n])
        with state.open('a') as fd:fd.write(stamp()+'\n')
    out=sp.check_output(lean+['-DautoImplicit=false','Audit.lean'],text=True)
    print(out)
    if 'sorryAx' in out or 'depends on axioms: [propext, Classical.choice, Quot.sound]' not in out:raise ValueError('Inspect axiom report')
if __name__=='__main__':main()
