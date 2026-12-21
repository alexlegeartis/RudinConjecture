import base64,gzip,hashlib,itertools,json,math,resource,sys
resource.setrlimit(resource.RLIMIT_CPU,(5,6))
resource.setrlimit(resource.RLIMIT_AS,(128*2**20,128*2**20))
H={tuple(k) for k in [[310,323,1222],[465,472,1232],[74,759,1240],[161,244,1245],[369,616,1273],[178,1011,1309],[67,841,1314],[287,871,1314],[195,976,1331],[221,957,1334],[304,371,1340],[143,612,1340],[392,471,1343],[91,865,1376],[112,299,1377],[139,987,1378],[69,1085,1384],[483,605,1403],[167,1003,1406],[127,1219,1452],[179,564,1463],[182,747,1469],[82,203,1474],[122,1243,1475],[99,806,1477],[98,1275,1498],[148,737,1501],[104,1281,1507],[86,1314,1535],[273,697,1544],[73,1334,1552],[225,1148,1562],[97,1339,1566],[175,1243,1572],[111,722,1573],[299,724,1575],[447,530,1577],[186,1079,1577],[327,404,1603],[190,1248,1633],[343,508,1635],[193,1200,1643],[298,933,1651],[358,851,1653],[247,828,1660],[104,1413,1661],[357,596,1673],[103,1269,1696],[269,722,1713],[364,768,1717],[98,1331,1737],[221,686,1740],[116,915,1751],[208,595,1763],[135,1078,1763],[112,1445,1767],[137,1326,1769],[188,1115,1773],[172,1065,1805],[139,1378,1829],[161,913,1833],[268,1165,1833],[248,815,1863],[609,679,1870],[130,1309,1881],[393,731,1898],[510,763,1903],[178,1079,1921],[372,493,1936]]}
v0=int("1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffded7e5ebe5fffedb7f8507f77fe6fdcf7f5e7f679f78edbe5ffcfbeffe8ffffd9f7bd7ce3dbeffda6dbe7c6dedfbaefff7e3fcb3d6f9df5f7cbea63bbb7dedfffeb57e3f37f7fe1fffffaca7bf2e5f6fb4bd9d77f417e77fbf6ff7f78f7ef6cf6fbb6f7abfd5fa7f3f1e3ffef777f3e6ee7d1fdfb75b36ece1adbf827ff6d7cfb7eaf6eb7b1497fb6548780000000000000000000000000",16)
def key(i,j,k,d):
    b,c,e=j-i,k-i,d-i
    g=math.gcd(b,math.gcd(c,e))
    if b+c>e:b,c=e-c,e-b
    return b//g,c//g,e//g
def eligible(k):return k[2]<=1212 or k[0]<=64 or k in H
def tape(n,h):
    z=gzip.decompress(base64.b64decode(sys.stdin.buffer.readline().strip(),validate=True))
    if n is not None:assert len(z)==n
    if h is not None:assert hashlib.sha256(z).hexdigest()==h
    return json.loads(z)
def add(cache,O):
    for k,val in O:
        k=tuple(k)
        assert eligible(k) and k not in cache and val in (0,1)
        cache[k]=bool(val)
def avail(p,d):
    ks={key(*t,d) for t in itertools.combinations(p,3)}
    if any(cache.get(k) is False for k in ks):return False
    assert all(k in cache or not eligible(k) for k in ks)
    return True
def verify_witness(p,rec):
    d,(t,k)=rec
    assert t==sorted(set(t)) and all(x in p for x in t) and p[-1]<d<=2020
    assert tuple(k)==key(*t,d) and cache[tuple(k)] is False
def scan(p,trace):
    hi=2020
    for i,(j,b,d) in enumerate(trace):
        assert j==20-i and b==min(hi,101*j)
        assert all(not avail(p,x) for x in range(p[-1]+1 if d is None else d+1,b+1))
        if d is None:
            assert i==len(trace)-1
            return []
        assert p[-1]<d<=b and avail(p,d)
        hi=d-1
        if j==len(p):
            assert i==len(trace)-1
            return [x for x in range(d,p[-1],-1) if avail(p,x)]
    assert False,"unverified incomplete reserve scan"
nodes=0
def verify(node,open_ok=False):
    global nodes
    nodes+=1
    p=node["prefix"]
    expected=scan(p,node["trace"])
    assert expected==node["choices"]
    vv=(1<<2021)-(1<<(p[-1]+1))
    seen=set()
    for w in node["negative"]:
        verify_witness(p,w)
        assert w[0] not in seen
        seen.add(w[0])
        vv^=1<<w[0]
    assert vv==int(node["tail"],16)
    actual=[s["prefix"][-1] for s in node["children"]]
    if node["closed"]:
        assert expected==actual
    else:
        assert open_ok and p==[0,101,102,303,392] and not actual and len(expected)==7
    for s in node["children"]:
        assert s["prefix"][:-1]==p
        verify(s)
if sys.argv[1]=="first":
    old=tape(64700,"ff51591ed4cd8d8e16707dc9961bc7849fc7413faecb9fe9fe1010f85e7c27b3")
    mid=tape(48713,"523dade8f34b645f57cb8a084912b59443c238d4013a1c36242c750723325c7a")
    lower=tape(4278,"78b6683cb0dd4932214049fd5683bb6ca9a81a0329ddd93a2571e34474e7d04a")
    w=tape(395991,"3639f1520b8338f275d7d8b3f51965e910679b9121af72c5dc6649fc29d60203")
    cache={key(0,101,102,d):bool(v0>>d&1) for d in range(103,2021)}
    assert [len(y["oracle"]) for y in (old,mid,lower,w)]==[2127,1177,129,7907]
    for y in (old,mid,lower,w):add(cache,y["oracle"])
    p=w["parent"]
    assert p==[0,101,102,303] and w["band"]==[390,403]
    assert [d for d in range(403,389,-1) if avail(p,d)]==w["roots"]==[402,396,393,392]
    assert [s["prefix"][-1] for s in w["subtrees"]]==w["roots"]
    assert set(range(390,404))-{a for a,_ in w["guards"]}==set(w["roots"])
    for a in w["guards"]:verify_witness(p,a)
    for s in w["subtrees"]:
        assert s["prefix"][:-1]==p
        verify(s,True)
    assert nodes==12 and sum(s["closed"] for s in w["subtrees"])==3
    mark=w["subtrees"][-1]
    y=json.dumps(dict(cache=list(cache.items()),p=mark["prefix"],choices=mark["choices"]),
                 separators=(",",":")).encode()
    print("FIRST",nodes,len(cache),len(y),hashlib.sha256(y).hexdigest())
    print("MERGE",base64.b64encode(gzip.compress(y,compresslevel=9,mtime=0)).decode())
else:
    assert sys.argv[1]=="tail"
    u=tape(None,sys.argv[2])
    assert u["p"]==[0,101,102,303,392] and u["choices"]==[490,489,468,446,437,416,402]
    cache={tuple(k):bool(x) for k,x in u["cache"]}
    tail=tape(271341,"4468b370f499f66a4074fd6bd56676309cba474cde68f7103f7edc0168719153")
    assert len(tail["oracle"])==4448
    add(cache,tail["oracle"])
    assert [s["prefix"][-1] for s in tail["children"]]==u["choices"]
    for s in tail["children"]:
        assert s["prefix"][:-1]==u["p"] and s["closed"]
        verify(s)
    assert nodes==7
    print("TAIL",nodes,len(cache),resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
