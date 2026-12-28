"""Stage the two pinned OpenAI/math revisions and project files in a new directory."""
from pathlib import Path
import hashlib,shutil,subprocess,sys
repo, dest = map(lambda x:Path(x).resolve(),sys.argv[1:])
d=Path(__file__).resolve().parent
dest.mkdir(parents=True,exist_ok=False)
rows=[line.split('\t') for line in (d/'sources.tsv').read_text().splitlines()]
by_revision={}
for n,sha,r in rows:
    rel=n.replace('.','/')+'.lean'
    if r in ('JSP001047','adaptation'):
        origin=(d.parent if r=='JSP001047' else d/'adaptations')/rel
        target=dest/'src'/rel
        target.parent.mkdir(exist_ok=True,parents=True)
        shutil.copyfile(origin,target)
    else:
        assert r in ('0364b3e06d1c3b91010358658966a9ae79491f15','25d68c071b4859f800ddbe07a3d51f37830104d2')
        by_revision.setdefault(r,[]).append(rel)
for rev,paths in by_revision.items():
    proc=subprocess.Popen(['git','-C',str(repo),'cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    for rel in paths:
        proc.stdin.write((rev+':lean/'+rel+'\n').encode())
        proc.stdin.flush()
        info=proc.stdout.readline().split()
        if len(info)!=3 or info[1]!=b'blob':raise RuntimeError((rev,rel,info))
        data=proc.stdout.read(int(info[2]))
        if proc.stdout.read(1)!=b'\n':raise ValueError(rel)
        f=dest/'src'/rel
        f.parent.mkdir(exist_ok=True,parents=True)
        f.write_bytes(data)
    proc.stdin.close()
    if proc.wait():raise RuntimeError(rev)
for n,sha,_ in rows:
    path=dest/'src'/(n.replace('.','/')+'.lean')
    if hashlib.sha256(path.read_bytes()).hexdigest()!=sha:raise ValueError(path)
for file in ['replicate.py','CheckNew.lean','Audit.lean','ReplayChain.lean','chain','README.md','sources.tsv','lean-toolchain','lake-manifest.json','lakefile.toml','ADAPTATIONS.md','LICENSE']:
    shutil.copyfile(d/file,dest/file)
print('Verified',len(rows),'source files in',dest)
