import base64,gzip,hashlib,itertools,json,math,resource,sys
resource.setrlimit(resource.RLIMIT_CPU,(4,5))
resource.setrlimit(resource.RLIMIT_AS,(128*2**20,128*2**20))
def tape(n,h):
    z=gzip.decompress(base64.b64decode(sys.stdin.buffer.readline().strip(),validate=True))
    assert len(z)==n and hashlib.sha256(z).hexdigest()==h
    return json.loads(z)
old=tape(64700,"ff51591ed4cd8d8e16707dc9961bc7849fc7413faecb9fe9fe1010f85e7c27b3")
new=tape(48713,"523dade8f34b645f57cb8a084912b59443c238d4013a1c36242c750723325c7a")
hints={tuple(k) for k in [[310,323,1222],[465,472,1232],[74,759,1240],[161,244,1245],[369,616,1273],[178,1011,1309],[67,841,1314],[287,871,1314],[195,976,1331],[221,957,1334],[304,371,1340],[143,612,1340],[392,471,1343],[91,865,1376],[112,299,1377],[139,987,1378],[69,1085,1384],[483,605,1403],[167,1003,1406],[127,1219,1452],[179,564,1463],[182,747,1469],[82,203,1474],[122,1243,1475],[99,806,1477],[98,1275,1498],[148,737,1501],[104,1281,1507],[86,1314,1535],[273,697,1544],[73,1334,1552],[225,1148,1562],[97,1339,1566],[175,1243,1572],[111,722,1573],[299,724,1575],[447,530,1577],[186,1079,1577],[327,404,1603],[190,1248,1633],[343,508,1635],[193,1200,1643],[298,933,1651],[358,851,1653],[247,828,1660],[104,1413,1661],[357,596,1673],[103,1269,1696],[269,722,1713],[364,768,1717],[98,1331,1737],[221,686,1740],[116,915,1751],[208,595,1763],[135,1078,1763],[112,1445,1767],[137,1326,1769],[188,1115,1773],[172,1065,1805],[139,1378,1829],[161,913,1833],[268,1165,1833],[248,815,1863],[609,679,1870],[130,1309,1881],[393,731,1898],[510,763,1903],[178,1079,1921],[372,493,1936]]}
v=int("1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffded7e5ebe5fffedb7f8507f77fe6fdcf7f5e7f679f78edbe5ffcfbeffe8ffffd9f7bd7ce3dbeffda6dbe7c6dedfbaefff7e3fcb3d6f9df5f7cbea63bbb7dedfffeb57e3f37f7fe1fffffaca7bf2e5f6fb4bd9d77f417e77fbf6ff7f78f7ef6cf6fbb6f7abfd5fa7f3f1e3ffef777f3e6ee7d1fdfb75b36ece1adbf827ff6d7cfb7eaf6eb7b1497fb6548780000000000000000000000000",16)
def norm(i,j,k,d):
    b,c,e=j-i,k-i,d-i
    g=math.gcd(b,math.gcd(c,e))
    if b+c>e:b,c=e-c,e-b
    return (b//g,c//g,e//g)
def ok_shape(k):return k[2]<=1212 or k[0]<=64 or k in hints
cache={norm(0,101,102,d):bool(v>>d&1) for d in range(103,2021)}
assert len(old["oracle"])==2127 and len(new["oracle"])==1177
for entries in (old["oracle"],new["oracle"]):
    for k,x in entries:
        k=tuple(k)
        assert k not in cache and ok_shape(k) and x in (0,1)
        cache[k]=bool(x)
def avail(p,d):
    keys={norm(*t,d) for t in itertools.combinations(p,3)}
    if any(cache.get(k) is False for k in keys):return False
    assert all(k in cache or not ok_shape(k) for k in keys)
    return True
def trace(p,steps):
    hi=2020
    for i,(j,b,d) in enumerate(steps):
        assert j==20-i and b==min(hi,101*j)
        assert all(not avail(p,x) for x in range(p[-1]+1 if d is None else d+1,b+1))
        if d is None:
            assert i==len(steps)-1
            return None
        assert p[-1]<d<=b and avail(p,d)
        hi=d-1
        if j==len(p):
            assert i==len(steps)-1
            return d
    assert False,"unfinished trace"
parent=new["parent"]
assert parent==[0,101,102,303,404] and old["prefix"]==parent+[498]
assert old["trace"][2][0]==parent and trace(parent,old["trace"][2][1])==498
child,=new["children"]
assert child["prefix"]==parent+[491] and child["label"]==491 and child["terminal"]
assert avail(parent,491)
assert trace(child["prefix"],child["trace"]) is None and child["trace"][-1]==[9,909,None]
assert len(new["upper"])==38
assert {d for d,_ in new["upper"]}==set(range(466,506))-{491,498}
assert len(child["negative"])==741 and len({d for d,_ in child["negative"]})==741
rows={}
used=set()
for state,records in ((parent,new["upper"]),(child["prefix"],child["negative"])):
    for d,(t,k) in records:
        i,j,b=t
        assert i<j<b<=state[-1]<d<=2020 and all(x in state for x in t)
        assert tuple(k)==norm(i,j,b,d) and cache[tuple(k)] is False
        tup=j-i,b-i
        rows[tup]=rows.get(tup,0)|(1<<(d-i))
        used.add(tuple(k))
assert len(rows)==19 and len(used)==766
fresh={tuple(k) for k,x in new["oracle"] if x==0}
assert len(fresh)==308 and fresh<=used
start=(1<<2021)-(1<<102)
all_live=(1<<2021)-1
def adv(p,v,a):
    v &= ~((1<<(a+1))-1)
    for i,j in itertools.combinations(p,2):
        v &= (all_live^rows.get((j-i,a-i),0))<<i
    return v
p=parent[:2]
v=start
for a in parent[2:]:
    v=adv(p,v,a);p.append(a)
assert v&((1<<506)-(1<<466))==(1<<491)|(1<<498)
z=adv(p,v,491)
assert z==int(child["mask"],16) and z.bit_count()==788
lim=2021
for j in range(20,6,-1):
    lim=max(0, (z&((1<<min(lim,101*j+1))-1)).bit_length()-1)
assert z&((1<<min(lim,101*6+1))-1)==0
print("VALID",len(rows),len(used),len(fresh),len(new["oracle"]),z.bit_count(),
      resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
