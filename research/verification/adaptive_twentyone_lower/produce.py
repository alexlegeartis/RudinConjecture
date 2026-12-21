import base64,gzip,hashlib,itertools,json,math,resource,subprocess,sys,time
from pathlib import Path
resource.setrlimit(resource.RLIMIT_CPU,(17,18))
resource.setrlimit(resource.RLIMIT_AS,(256000*1024,256000*1024))
v=int("1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffded7e5ebe5fffedb7f8507f77fe6fdcf7f5e7f679f78edbe5ffcfbeffe8ffffd9f7bd7ce3dbeffda6dbe7c6dedfbaefff7e3fcb3d6f9df5f7cbea63bbb7dedfffeb57e3f37f7fe1fffffaca7bf2e5f6fb4bd9d77f417e77fbf6ff7f78f7ef6cf6fbb6f7abfd5fa7f3f1e3ffef777f3e6ee7d1fdfb75b36ece1adbf827ff6d7cfb7eaf6eb7b1497fb6548780000000000000000000000000",16)
hint={tuple(a) for a in [[310,323,1222],[465,472,1232],[74,759,1240],[161,244,1245],[369,616,1273],[178,1011,1309],[67,841,1314],[287,871,1314],[195,976,1331],[221,957,1334],[304,371,1340],[143,612,1340],[392,471,1343],[91,865,1376],[112,299,1377],[139,987,1378],[69,1085,1384],[483,605,1403],[167,1003,1406],[127,1219,1452],[179,564,1463],[182,747,1469],[82,203,1474],[122,1243,1475],[99,806,1477],[98,1275,1498],[148,737,1501],[104,1281,1507],[86,1314,1535],[273,697,1544],[73,1334,1552],[225,1148,1562],[97,1339,1566],[175,1243,1572],[111,722,1573],[299,724,1575],[447,530,1577],[186,1079,1577],[327,404,1603],[190,1248,1633],[343,508,1635],[193,1200,1643],[298,933,1651],[358,851,1653],[247,828,1660],[104,1413,1661],[357,596,1673],[103,1269,1696],[269,722,1713],[364,768,1717],[98,1331,1737],[221,686,1740],[116,915,1751],[208,595,1763],[135,1078,1763],[112,1445,1767],[137,1326,1769],[188,1115,1773],[172,1065,1805],[139,1378,1829],[161,913,1833],[268,1165,1833],[248,815,1863],[609,679,1870],[130,1309,1881],[393,731,1898],[510,763,1903],[178,1079,1921],[372,493,1936]]}
assert len(hint)==69
def norm(i,j,k,d):
    b,c,e=j-i,k-i,d-i
    g=math.gcd(b,math.gcd(c,e))
    if b+c>e:b,c=e-c,e-b
    return b//g,c//g,e//g
def eligible(k):
    return k[2]<=1212 or k[0]<=64 or k in hint
cache={norm(0,101,102,d):bool(v>>d&1) for d in range(103,2021)}
assert len(cache)==1918 and sum(cache.values())==1613
prior_raw=gzip.decompress(base64.b64decode((Path(__file__).resolve().parents[1] / "adaptive_twentyone" / "oracle.json.gz.b64").read_bytes()))
assert hashlib.sha256(prior_raw).hexdigest()=="ff51591ed4cd8d8e16707dc9961bc7849fc7413faecb9fe9fe1010f85e7c27b3"
prior=json.loads(prior_raw)
assert prior["prefix"]==[0,101,102,303,404,498] and len(prior["oracle"])==2127
for k,ans in prior["oracle"]:
    k=tuple(k)
    assert k not in cache and eligible(k) and ans in (0,1)
    cache[k]=bool(ans)
second_raw=gzip.decompress(base64.b64decode((Path(__file__).resolve().parents[1] / "adaptive_twentyone_neighbors" / "oracle.json.gz.b64").read_bytes()))
assert hashlib.sha256(second_raw).hexdigest()=="523dade8f34b645f57cb8a084912b59443c238d4013a1c36242c750723325c7a"
second=json.loads(second_raw)
assert second["parent"]==prior["prefix"][:-1] and len(second["oracle"])==1177
for k,ans in second["oracle"]:
    k=tuple(k)
    assert k not in cache and eligible(k) and ans in (0,1)
    cache[k]=bool(ans)
start=time.perf_counter()
p0=[0,101,102]
s=subprocess.Popen([sys.argv[1]],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
live_reads=cache_reads=0
oracle=[]
trace=[]
try:
    def query(k):
        if len(oracle)>=40000 or time.perf_counter()-start>=17.0:
            raise RuntimeError("probe limit")
        s.stdin.write("%d %d %d\n"%k);s.stdin.flush()
        ret=s.stdout.readline().strip()
        assert ret in ("0","1"),ret
        b=ret=="1";cache[k]=b;oracle.append((k,int(b)))
        return b
    def check(p,d):
        global cache_reads
        pending={}
        for t in itertools.combinations(p,3):
            k=norm(*t,d)
            if k in cache:
                cache_reads+=1
                if not cache[k]:return t,k
            elif eligible(k):
                pending.setdefault(k,t)
        for k,t in sorted(pending.items(),key=lambda kv:(kv[0][2],kv[0][0],kv[0][1])):
            if not query(k):return t,k
        return None
    def single_node(p):
        lo=p[-1]+1
        bad={}
        good=set()
        steps=[]
        hi=2020
        for j in range(20,len(p)-1,-1):
            hit=None
            upper=min(hi,101*j)
            for d in range(upper,lo-1,-1):
                if d not in bad and d not in good:
                    w=check(p,d)
                    if w is not None:bad[d]=w
                    else:good.add(d)
                if d in good:
                    hit=d;break
            steps.append((j,upper,hit))
            if hit is None:break
            hi=hit-1
        mask=(1<<2021)-(1<<lo)
        for d in bad:mask^=1<<d
        def choices(v,h,r):
            top=2021
            for i in range(h+r-1,h,-1):
                b=v&((1<<min(top,101*i+1))-1)
                top=max(0,b.bit_length()-1)
            return v&((1<<min(top,101*h+1))-1)
        assert (choices(mask,len(p),21-len(p))==0)==(hit is None)
        assert all(norm(*t,d)==k and not cache[k] for d,(t,k) in bad.items())
        return dict(label=p[-1],prefix=p,terminal=hit is None,trace=steps,mask=hex(mask),negative=sorted(bad.items()))
    parent=[0,101,102,303,404]
    lower={}
    live=[]
    for a in range(465,404,-1):
        w=check(parent,a)
        if w is None: live.append(a)
        else: lower[a]=w
    print("PARENT_LOWER",live,len(lower),len(oracle),flush=True)
    children=[]
    for a in live[:4]:
        child=single_node(parent+[a])
        children.append(child)
        print("CHILD",a,child["terminal"],len(child["negative"]),len(oracle),json.dumps(child["trace"]),flush=True)
        if not child["terminal"]:break
    packet=dict(parent=parent,live=live,children=children,lower=sorted(lower.items()),oracle=oracle)
    raw=json.dumps(packet,separators=(",",":")).encode()
    gz=gzip.compress(raw,compresslevel=9,mtime=0)
    print("DONE",len(children),len(lower),len(oracle),cache_reads,len(raw),
          hashlib.sha256(raw).hexdigest(),len(gz),hashlib.sha256(gz).hexdigest(),
          time.perf_counter()-start,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
    print("WIRE",base64.b64encode(gz).decode(),flush=True)
finally:
    s.stdin.close()
    assert s.wait(timeout=1)==0
