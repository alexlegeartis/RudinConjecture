import csv,collections,hashlib,lzma,math,pathlib,re,sys
D=pathlib.Path(sys.argv[1])
K=(D/"keys.csv").read_bytes();S=(D/"Sparse96.lean").read_text();raw=lzma.decompress((D/"table.raw.xz").read_bytes())
assert hashlib.sha256(K).hexdigest()=="1e051e4182948227f031a9a2ed81599b48814a30626c3fda6325bea5df94d227"
assert hashlib.sha256(S.encode()).hexdigest()=="c4854a981311b0d10f26e979ab9f853c742738e131fc6b3ea9cbd0005de88bf9"
assert hashlib.sha256(raw).hexdigest()=="089cba5eb65eedb2a62b161aa8a1a545e8de9cdb0d914c4770226927eb5cf613"
assert len(raw)==97**3
CSV=list(csv.DictReader(K.decode().splitlines()));rows={}
for t in CSV:
    b,c,d=[int(t[k]) for k in ("b","c","d")]
    assert 0<b<c<d<=96 and b+c<=d and math.gcd(b,c,d)==1
    assert int(t["maxScale96"])==96//d and int(t["maxScale51"])==51//d
    assert ((b,c,d)==(1,2,3) and t["source"]=="Fermat0123" and raw[(d*97+c)*97+b]==0) or ((b,c,d)!=(1,2,3) and t["source"]=="unproved" and raw[(d*97+c)*97+b]==1)
    assert (b,c,d) not in rows
    rows[(b,c,d)]=t["source"]
assert len(rows)==4774 and (1,2,11) not in rows and set(k for k,s in rows.items() if s=="Fermat0123")=={(1,2,3)}
l=S.splitlines(); core=l[5].strip(); vals=[int(t,16) for t in re.findall(r"0x[0-9a-f]+",core)]; assert len(vals)==97
def tree(i,j):
    if i==j:return hex(vals[i])
    m=(i+j)//2
    return f"(if c ≤ {m} then {tree(i,m)} else {tree(m+1,j)})"
assert tree(0,96)==core and l[6]=="def table (b c : Nat) : Nat := (cols c >>> (97*b)) &&& (2^97-1)"
count=collections.Counter();used=set();fermot=[]
for c in range(2,96):
 for b in range(1,c):
  for d in range(c+1,97):
    i,j=min((b,c),(d-c,d-b));g=math.gcd(i,j,d);v=(i//g,j//g,d//g)
    allow=bool(vals[c]>>(97*b+d)&1)
    assert allow==(v not in rows),(b,c,d,v)
    count["ordered"]+=1
    if not allow:
        count["zero"]+=1;used.add(v)
        if v==(1,2,3):fermot.append((b,c,d))
assert used==set(rows) and fermot==[(i,2*i,3*i) for i in range(1,33)]
print(dict(count),len(used),len(fermot));print("Fermat raw 1,2,3 =0; 4,773 exporter selected marker=1, not proved.")

