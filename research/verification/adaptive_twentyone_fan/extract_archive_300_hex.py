import hashlib,json,lzma,math,re,sys,collections
from pathlib import Path
packet,p300,p302,source=map(Path,sys.argv[1:5])
assert len(sys.argv)==5
def raw(p,xz,decoded=None):
    b=p.read_bytes()
    assert hashlib.sha256(b).hexdigest()==xz
    q=lzma.decompress(b)
    if decoded: assert hashlib.sha256(q).hexdigest()==decoded
    return json.loads(q)
proof=raw(packet,"28ee9521b20fa0b7b2f3737f43cc413e93b9690e5f5b3424936b4c972809fdb3","89becc67d2ea268603e9ccab8e7328d856515a015a12c71fb7765f08d1987229")
new=raw(p300,"792ba797bc92b740b2c5e461174fa128d7ab98d27b60ef5e07dc250829c54d56","44d02f5255aec1392ec5db6cb72818188168e687218efe2081d8ae9da102a4a2")
old=raw(p302,"a139af4342b468894b8125355b556883704b182d9f4fedeb49f6b3031be4ddb8","f076c185ae01d111510883462fa4bb8c4a4c8062c4114277eea23a0c081a8874")
s=source.read_bytes()
assert hashlib.sha256(s).hexdigest()=="6b5ff1892f17ca3917017ed0ac54d823a20a60073e4fd43a5833d8ad0b26dcef"
v=int(re.search(r'^v=int\("([0-9a-f]+)",16\)',s.decode(),re.M)[1],16)
def normal(b,c,d):
    assert 0<b<c<d<=2020
    i,j=min((b,c),(d-c,d-b))
    g=math.gcd(i,j,d)
    return i//g,j//g,d//g
val={normal(101,102,d): (v>>d)&1 for d in range(103,2021)}
assert len(val)==1918 and sum(val.values())==1613
for obj,tag,n in [(old,302,20028),(new,300,17937)]:
    assert obj["prefix"]==[0,101,102,tag]
    assert obj["arrival"]==[[101,102,tag],1] and obj["oracle"][0]==obj["arrival"]
    assert len(obj["oracle"])==n and val[(101,102,tag)]==1
    for k,a in obj["oracle"][1:]:
        k=tuple(k)
        assert k not in val and k==normal(*k) and a in (0,1)
        val[k]=a
assert len(val)==39881
rows={(b,c):int(m,16) for b,c,m in proof["rows"]}
assert len(rows)==644 and sum(m.bit_count() for m in rows.values())==3712
assert list(rows)==sorted(set(rows))
archive={p:0 for p in rows}
seen=set()
for (b,c,d),t in new["cuts"]:
    assert (b,c,d) not in seen and tuple(t)==normal(b,c,d) and val[tuple(t)]==0
    seen.add((b,c,d))
    if (b,c) in archive and d<=707: archive[b,c]|=1<<d
assert len(seen)==5410
assert all(m & archive[k] == m for k,m in rows.items())
control=[0,101,102,300,305,442,601]
import itertools
checks=[]
for a,b,c,d in itertools.combinations(control,4):
    t=(b-a,c-a,d-a)
    assert val[normal(*t)]==1
    assert (archive.get(t[:2],0)>>t[2])&1==0
    checks.append(t)
assert len(checks)==35 and all(i*101>=x for i,x in enumerate(control))
out=[[1024*b+c,m] for (b,c),m in archive.items()]
compressed=json.dumps([[k,hex(m)] for k,m in out],separators=(",",":")).encode()
print(f"ROWS {len(out)}, masked bits {sum(m.bit_count() for _,m in out)}, proof bits {sum(m.bit_count() for m in rows.values())}, checked positive control {len(checks)}",file=sys.stderr)
print(f"RAW {len(compressed)} {hashlib.sha256(compressed).hexdigest()}",file=sys.stderr)
print(compressed.decode(),end="")

