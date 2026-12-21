import base64,gzip,hashlib,itertools,json,math,re,resource,sys
resource.setrlimit(resource.RLIMIT_CPU,(4,5))
resource.setrlimit(resource.RLIMIT_AS,(128*2**20,128*2**20))
raw=gzip.decompress(base64.b64decode(sys.stdin.buffer.read(100000).strip(),validate=True))
assert len(raw)==64700 and hashlib.sha256(raw).hexdigest()=="ff51591ed4cd8d8e16707dc9961bc7849fc7413faecb9fe9fe1010f85e7c27b3"
w=json.loads(raw)
hint={tuple(a) for a in [[310,323,1222],[465,472,1232],[74,759,1240],[161,244,1245],[369,616,1273],[178,1011,1309],[67,841,1314],[287,871,1314],[195,976,1331],[221,957,1334],[304,371,1340],[143,612,1340],[392,471,1343],[91,865,1376],[112,299,1377],[139,987,1378],[69,1085,1384],[483,605,1403],[167,1003,1406],[127,1219,1452],[179,564,1463],[182,747,1469],[82,203,1474],[122,1243,1475],[99,806,1477],[98,1275,1498],[148,737,1501],[104,1281,1507],[86,1314,1535],[273,697,1544],[73,1334,1552],[225,1148,1562],[97,1339,1566],[175,1243,1572],[111,722,1573],[299,724,1575],[447,530,1577],[186,1079,1577],[327,404,1603],[190,1248,1633],[343,508,1635],[193,1200,1643],[298,933,1651],[358,851,1653],[247,828,1660],[104,1413,1661],[357,596,1673],[103,1269,1696],[269,722,1713],[364,768,1717],[98,1331,1737],[221,686,1740],[116,915,1751],[208,595,1763],[135,1078,1763],[112,1445,1767],[137,1326,1769],[188,1115,1773],[172,1065,1805],[139,1378,1829],[161,913,1833],[268,1165,1833],[248,815,1863],[609,679,1870],[130,1309,1881],[393,731,1898],[510,763,1903],[178,1079,1921],[372,493,1936]]}
v=int("1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffded7e5ebe5fffedb7f8507f77fe6fdcf7f5e7f679f78edbe5ffcfbeffe8ffffd9f7bd7ce3dbeffda6dbe7c6dedfbaefff7e3fcb3d6f9df5f7cbea63bbb7dedfffeb57e3f37f7fe1fffffaca7bf2e5f6fb4bd9d77f417e77fbf6ff7f78f7ef6cf6fbb6f7abfd5fa7f3f1e3ffef777f3e6ee7d1fdfb75b36ece1adbf827ff6d7cfb7eaf6eb7b1497fb6548780000000000000000000000000",16)
def norm(i,j,k,d):
    b,c,e=j-i,k-i,d-i
    g=math.gcd(b,math.gcd(c,e))
    if b+c>e:b,c=e-c,e-b
    return b//g,c//g,e//g
def eligible(k):return k[2]<=1212 or k[0]<=64 or k in hint
cache={norm(0,101,102,d):bool(v>>d&1) for d in range(103,2021)}
oracle=w["oracle"]
assert len(oracle)==2127 and len(cache)==1918 and sum(cache.values())==1613
for k,b in oracle:
    k=tuple(k)
    assert b in (0,1) and k not in cache and eligible(k)
    cache[k]=bool(b)
def recorded(p,d):
    keys={norm(*t,d) for t in itertools.combinations(p,3)}
    if any(cache.get(k) is False for k in keys): return False
    assert all(k in cache or not eligible(k) for k in keys),"unknown never used as a live witness"
    return True
p=[0,101,102]
for pref,steps,_,_,fresh in w["trace"]:
    assert pref==p and fresh<=len(oracle)
    hi=2020
    reached=False
    for i,(j,b,d) in enumerate(steps):
        assert j==20-i and b==min(hi,101*j)
        lower=p[-1]+1 if d is None else d+1
        assert all(not recorded(p,x) for x in range(lower,b+1))
        if d is None:
            assert i==len(steps)-1
            break
        assert p[-1]<d<=b and recorded(p,d)
        hi=d-1
        if j==len(p):
            assert i==len(steps)-1
            p=p+[d]
            reached=True
    if not reached:
        assert p==w["prefix"] and d is None
assert p==[0,101,102,303,404,498] and w["remaining"]==15
rows={}
rejected=set()
used=set()
for d,(t,k) in w["reject"]:
    i,j,a=t
    assert t==sorted(set(t)) and all(x in p for x in t) and p[-1]<d<=2020
    assert tuple(k)==norm(i,j,a,d) and cache[tuple(k)] is False and d not in rejected
    tag=(j-i,a-i)
    rows[tag]=rows.get(tag,0)|(1<<(d-i))
    rejected.add(d)
    used.add(tuple(k))
assert len(rows)==19 and len(rejected)==len(used)==755
V=(1<<2021)-(1<<(1+p[-1]))
for d in rejected:V^=1<<d
assert V==int(w["mask"],16) and V.bit_count()==767
projected=(1<<2021)-(1<<102)
all_live=(1<<2021)-1
s=p[:2]
for a in p[2:]:
    projected &= ~((1<<(a+1))-1)
    for i,j in itertools.combinations(s,2):
        projected &= (all_live^rows.get((j-i,a-i),0))<<i
    s.append(a)
assert projected==V
top=2021
for j in range(20,6,-1):
    top=max(0,(V&((1<<min(top,101*j+1))-1)).bit_length()-1)
assert (V&((1<<min(top,101*6+1))-1))==0
print("VALID",len(p),len(rows),len(rejected),sum(not b for _,b in oracle),len(oracle),
      V.bit_count(),resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
