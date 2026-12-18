"""Reconstruct and check the twelve compressed inputs against the original source archive."""
from collections import Counter
from pathlib import Path
import hashlib
import re
import zipfile

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

out=Path(__file__).resolve().parent
path=out.parent/'A393032-Both.zip'
z=zipfile.ZipFile(path)
files=z.infolist()
assert hashlib.sha256(path.read_bytes()).hexdigest()=="982c6d3a6cc26160222b91562a1aa06109763e391ce92f33106ca8e8dd3bba41"

def rows():
 for k in sorted(f.filename for f in files if re.fullmatch(r'moduleChecks/late/BandBlock\d+\.lean',f.filename)):
  for line in z.read(k).decode().splitlines():
   if not line.startswith('def row'):continue
   m=re.fullmatch(r'(def row(\d+) : Row := ⟨\d+, \d+, \d+, \d+, \[)(.*)\]⟩',line)
   assert m,line[:80]
   sets=re.findall(r'⟨\((\d+),(\d+)\), (\d+), \[(.*?)\]⟩',m[3])
   ps=[]
   for a,b,t,ss in sets:
    steps=tuple(re.findall(r'⟨(\d+), (\d+), \((\d+),(\d+)\)⟩',ss))
    assert ss==', '.join('⟨%s, %s, (%s,%s)⟩'%p for p in steps)
    ps.append((a,b,t,steps))
   assert len(sets)>0 and len(sets)==m[3].count(']⟩')
   yield k,line,m[1],int(m[2]),ps

def rewrite(line,head,r,ps):
    if len(ps)==1:return line
    library=list(dict.fromkeys(t for *_,s in ps for t in s))
    n=len(library)
    slots={t:i for i,t in enumerate(library)}
    groups=[tuple(slots[t] for t in s) for *_,s in ps]
    # Build several disjoint frequent pairs in each pass.
    while True:
        count=Counter(pair for g in groups for pair in zip(g,g[1:]))
        new={}
        used=set()
        for pair,c in count.most_common():
            if c<6:break
            if not used.intersection(pair):
                used.update(pair)
                new[pair]=len(library)
                library.append(pair)
        if not new:break
        def replace(g):
            i=0
            while i<len(g):
                x=new.get(g[i:i+2])
                if x is None:
                    yield g[i]
                    i+=1
                else:
                    yield x
                    i+=2
        groups=[tuple(replace(g)) for g in groups]
    def code(i):return 'a'+str(i)
    ns='R'+str(r)
    pieces=['namespace '+ns]
    restored=[]
    for i,v in enumerate(library):
        if i<n:
            expr='⟨%s,%s,(%s,%s)⟩ :: xs'%v
            restored.append((v,))
        else:
            expr=f'{code(v[0])} ({code(v[1])} xs)'
            restored.append(restored[v[0]]+restored[v[1]])
        pieces.append(f'def {code(i)} (xs : List Step) : List Step := {expr}')
    pieces.append(f'end {ns}\nopen {ns} in\nset_option maxRecDepth 65536 in\nset_option maxHeartbeats 300000000 in')
    panels=[]
    for (a,b,t,s),g in zip(ps,groups):
        assert tuple(v for i in g for v in restored[i])==s
        steps=' ('.join(code(i) for i in g)+' []'+')'*(len(g)-1)
        panels.append(f'⟨({a},{b}),{t},{steps}⟩')
    pieces.append(head+',\n  '.join(panels)+']⟩')
    return '\n'.join(pieces)

def main():
    buf={}
    for k,line,head,r,ps in rows():
        if k not in buf:
            buf[k]=z.read(k).decode()
        assert buf[k].count(line)==1
        buf[k]=buf[k].replace(line,rewrite(line,head,r,ps))
    assert len(buf)==12
    before=after=0
    for k,s in buf.items():
        s=s.replace('set_option maxRecDepth 65536 in\nset_option maxHeartbeats 300000000 in\nnamespace R','namespace R')
        p=out/Path(k).name
        assert p.read_bytes()==s.encode(),p.name
        before+=len(z.read(k))
        after+=len(s.encode())
    print("Checked",len(buf),"tables.",before,"bytes compressed to",after)
if __name__=="__main__":
    main()
