import base64,gzip,hashlib,itertools,json,math,sys
def tape(n,h):
    x=gzip.decompress(base64.b64decode(sys.stdin.buffer.readline().strip(),validate=True))
    assert len(x)==n and hashlib.sha256(x).hexdigest()==h
    return json.loads(x)
one=tape(395991,"3639f1520b8338f275d7d8b3f51965e910679b9121af72c5dc6649fc29d60203")
two=tape(271341,"4468b370f499f66a4074fd6bd56676309cba474cde68f7103f7edc0168719153")
assert one["parent"]==[0,101,102,303] and one["roots"]==[402,396,393,392]
assert two["prefix"]==one["parent"]+[392]
qs=one["subtrees"]; qs[-1]["children"]=two["children"];qs[-1]["closed"]=True
assert [x["prefix"][-1] for x in qs]==one["roots"]
def key(i,j,a,d):
    b,c,e=j-i,a-i,d-i
    g=math.gcd(b,math.gcd(c,e))
    if b+c>e:b,c=e-c,e-b
    return b//g,c//g,e//g
raw=set()
used=set()
R={}
def add(p,ws):
    for d,((i,j,a),k) in ws:
        assert i<j<a<d and all(x in p for x in (i,j,a))
        assert tuple(k)==key(i,j,a,d)
        b,c,e=j-i,a-i,d-i
        raw.add((b,c,e))
        used.add(tuple(k))
        R[b,c]=R.get((b,c),0)|(1<<e)
nodes=0
def visit(q):
    global nodes
    nodes+=1
    assert q["closed"] and list(q["choices"])==[s["prefix"][-1] for s in q["children"]]
    add(q["prefix"],q["negative"])
    for t in q["children"]:visit(t)
add(one["parent"],one["guards"])
for q in qs:visit(q)
v=(1<<2021)-(1<<102)
W=(1<<2021)-1
p=[0,101]
def adv(p,v,a):
    v &= ~((1<<(a+1))-1)
    for i,j in itertools.combinations(p,2):v &= (W^R.get((j-i,a-i),0))<<i
    return v
for a in [102,303]:
    v=adv(p,v,a);p=p+[a]
def choice(v,h,r):
    top=2021
    for i in range(h+r-1,h,-1):
        b=v&((1<<min(top,101*i+1))-1)
        top=max(0,b.bit_length()-1)
    return v&((1<<min(top,101*h+1))-1)
def closed(p,v,q):
    n=21-len(p)
    assert n>0
    c=choice(v,len(p),n)
    seen=[a for a in range(2021) if c>>a&1]
    d={w["prefix"][-1]:w for w in q["children"]}
    assert all(a in d for a in seen),(p,seen)
    return 1+sum(closed(p+[a],adv(p,v,a),d[a]) for a in seen)
assert v&((1<<404)-(1<<390))==sum(1<<a for a in one["roots"])
active=[[q["prefix"][-1],closed(p+[q["prefix"][-1]],adv(p,v,q["prefix"][-1]),q)] for q in qs]
z=json.dumps([[b,c,hex(m)] for (b,c),m in sorted(R.items())],separators=(",",":")).encode()
masks=base64.b64encode(gzip.compress(z,compresslevel=9,mtime=0)).decode()
print(json.dumps(dict(nodes=nodes,raw=len(raw),keys=len(used),rowMasks=len(R),projected_walk_sizes=active,masksha=hashlib.sha256(z).hexdigest(),maskbytes=len(z))))
print(masks)
