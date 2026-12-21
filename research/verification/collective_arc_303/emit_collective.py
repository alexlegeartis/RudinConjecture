import sys
import math,json,itertools as it
P=[0,101,102,303];h=4
def key(b,c,d):
    if b+c>d:b,c=d-c,d-b
    g=math.gcd(b,c,d)
    return b//g,c//g,d//g
def cutshape(row):
    S=set()
    for (b,c),t in row.items():
        while t:
            w=t&-t; t-=w; S.add(key(b,c,w.bit_length()-1))
    return S

def enum(v):
    while v:
        w=v&-v;v-=w;yield w.bit_length()-1

blocks,hx,raw=json.load(open("plan.json"));A=int(hx,16)
rows={(b,c):t for b,c,t in raw}
def first(T,v):
    for a,b,c in it.combinations(T,3):
        if rows.get((b-a,c-a),0)>>(v-a)&1:
            return (b-a,c-a,v-a)
    return None
def conflict(T,y,z):
    assert y<z and y>max(T)
    for a,b in it.combinations(T,2):
        if rows.get((b-a,y-a),0)>>(z-a)&1:
            return (b-a,y-a,z-a)
    return None
def join(g,t):
    if t is not None:
        b,c,d=t;g[b,c]=g.get((b,c),0)|(1<<d)
def stat(g):
    return len(g),len(cutshape(g)),sum(t.bit_count() for t in g.values())

def gr(j,O):
    G={a:set() for a in O}
    for i,u in enumerate(O):
        for k,v in enumerate(O):
            if i<k and (A>>(33*(32*j+i)+1+k))&1:
                G[min(u,v)].add(max(u,v))
    return G

import heapq
r={}
V=[]
for v in range(304,809):
    t=first(P,v)
    if t is None:V.append(v)
    else:join(r,t)
assert [x for x,_ in blocks]==[x for x in V if x<=404]
def find(j,x,O):
    G=gr(j,O)
    def freeze(D):return tuple(tuple(sorted(c)) for c in D)
    initial=freeze([{v for v in O if v<=bound} for bound in [505,606,707,808]])
    queue=[(0,[],initial,0)]
    seen=set()
    while queue:
        cost,path,S,m=heapq.heappop(queue)
        if (S,m) in seen:continue
        seen.add((S,m))
        if not all(S):
            return cost,path,m,len(seen)
        for i,k in it.combinations(range(4),2):
            for back in (False,True):
                l=i if back else k
                new=tuple(v for v in S[l] if (any(w in G[v] for w in S[k]) if back else any(v in G[w] for w in S[i])))
                if len(new)>=len(S[l]):continue
                T=S[:l]+(new,)+S[l+1:]
                ys=tuple(v for v in S[i] if not back or v not in new)
                zs=tuple(w for w in S[k] if back or w not in new)
                pairs=sum(1 for v in ys for w in zs if v<w)
                mm=max(m,(5+k)*101)
                extra=sum(1 for v in V if max(x,m)<v<=mm and v not in G)
                cc=cost+3*len(ys)+pairs+extra+2
                step=(i+5,k+5,back,new,ys,zs)
                heapq.heappush(queue,(cc,path+[step],T,mm))
    assert False
proof=[]
for j,(x,O) in enumerate(blocks):
    cost,path,h,n=find(j,x,O)
    for v in V:
        if x<v<=h and v not in O:
            t=conflict(P,x,v)
            assert t
            join(r,t)
    for i,k,back,new,ys,zs in path:
        for y in ys:
            for z in zs:
                if y<z:
                    t=conflict(P+[x],y,z)
                    assert t
                    join(r,t)
    proof.append((x,path))
print('total',stat(r),sum(len(p) for _,p in proof),sum(len(a[4]) for _,p in proof for a in p),file=sys.stderr)


seq={x:[z[:3] for z in path] for x,path in proof}
def live(q,b,c):return q.get((b,c),0)
def seed(q):
    v=((1<<809)-1)&(-2<<303)
    for a,b,c in it.combinations(P,3):v&=~(live(q,b-a,c-a)<<a)
    return v
def adj(q,T,y):
    v=(-2<<y)
    for a,b in it.combinations(T,2):v&=~(live(q,b-a,y-a)<<a)
    return v
def make(q,v,x):
    U=v&adj(q,P,x)
    D={i:U&((1<<(101*i+1))-1) for i in range(5,9)}
    G={}
    acc=[]
    for i,k,back in seq[x]:
        ys=[];new=0
        for y in enum(D[i]):
            if y not in G:G[y]=adj(q,P+[x],y)
            w=G[y]&D[k]
            if back and w:new|=1<<y
            else:
                ys.append(y)
                if not back:new|=w
        if new==D[i if back else k] and new:continue
        D[i if back else k]=new
        acc.append((i,k,back,tuple(enum(new)),tuple(ys),()))
        if not new:return acc
    return None
def plan2(q):
    v=seed(q)
    pr=[]
    for x in enum(v&((1<<405)-1)):
        if x not in seq:return None
        a=make(q,v,x)
        if not a:return None
        pr.append((x,a))
    return pr
def addresses(x):
    L={(b-a,c-a) for a,b,c in it.combinations(P,3)}
    L|={(b-a,x-a) for a,b in it.combinations(P,2)}
    for y in V:
        if y>x and y<=707:
            L|={(b-a,y-a) for a,b in it.combinations(P+[x],2)}
    return L
assert plan2(r)
vs=seed(r)
addr={x:addresses(x) for x in seq}
for k in sorted(r,key=lambda k:(r[k].bit_count(),-k[1])):
    relevant=[x for x in seq if k in addr[x]]
    if k in {(b-a,c-a) for a,b,c in it.combinations(P,3)}:continue
    for d in reversed(list(enum(r[k]))):
        r[k]^=1<<d
        if not all(make(r,vs,x) for x in relevant):r[k]|=1<<d
    if not r[k]:del r[k]
proof=plan2(r)
assert proof
assert all((t & rows.get((b,c),0)) == t for (b,c),t in r.items())
assert stat(r)==(512,3096,3098)
assert sum(len(p) for _,p in proof)==85
print('after',stat(r),sum(len(p) for _,p in proof),sum(len(a[4]) for _,p in proof for a in p),file=sys.stderr)

print("import Std\n/- Isolated checker. Definitions from Checker and ok from Search are reproduced here for standalone use. -/\n/-! Executable prefix search, using only Lean's core library.\nThe proofs are in StrongRudin.Search. -/\nnamespace StrongRudin.Search\n\nabbrev Shape := Nat × Nat × Nat\n\n/-- A quartet is stored once, up to translation, positive scaling and reversal. -/\ndef key (b c d : Nat) : Shape :=\n  let g := Nat.gcd b (Nat.gcd c d)\n  if b+c ≤ d then (b/g,c/g,d/g) else ((d-c)/g,(d-b)/g,d/g)\n\ndef lookup (keep : Shape → Bool) (i j k l : Nat) := keep (key (j-i) (k-i) (l-i))\n\n/-- Bit d of row b c permits the quartet 0,b,c,d. -/\nabbrev Rows := Nat → Nat → Nat\n\n/-- Try a set bit and erase it. Running out of fuel fails closed. -/\ndef bits (f : Nat → Bool) : Nat → Nat → Bool\n  | 0, v => v == 0\n  | r+1, v =>\n    if v == 0 then true else\n    let i := v.log2\n    f i && bits f r (v ^^^ (2^i))\n\ndef restrict (f : Nat → Nat) : List Nat → Nat → Nat\n  | [], v => v\n  | i::p, v => restrict f p (v &&& f i)\n\n/-- For each pair i < j in the reversed prefix, intersect with the translated row. -/\ndef refineTail (row : Rows) (a : Nat) : List Nat → Nat → Nat\n  | [], v => v\n  | j::p, v =>\n    refineTail row a p (restrict (fun i => row (j-i) (a-i) <<< i) p v)\n\n/-- Reserve the last r hits from right to left. At each step the highest\navailable bit within the bound is at least as far as any feasible choice. -/\ndef choices (s : Nat) : Nat → Nat → Nat → Nat\n  | h, 0, v => v &&& (2^(s*h+1)-1)\n  | h, r+1, v =>\n    let next := choices s (h+1) r v\n    v &&& (2^(min (s*h+1) next.log2)-1)\n\ndef walk (row : Rows) (s : Nat) : Nat → List Nat → Nat → Bool\n  | 0, _, _ => false\n  | r+1, p, v =>\n    if v == 0 then true else\n    let hi := s*p.length+1\n    bits (fun a => walk row s r (a::p)\n      (refineTail row a p (v ^^^ (v &&& (2^(a+1)-1))))) hi (choices s p.length r v)\n\ndef check (row : Rows) (s last : Nat) : Bool := walk row s last [0] (2^(s*last+1)-2)\n\nend StrongRudin.Search\n\nnamespace StrongRudin.Search\ndef ok (row : Rows) (i j k l : Nat) : Bool :=\n  (row (j-i) (k-i)).testBit (l-i)\n\nnamespace CollectiveArc\ndef through (k : Nat) := 2^(k+1)-1\ndef mask (row : Rows) (a b c : Nat) := (row (b-a) (c-a)) <<< a\ndef seed (r : Rows) (a b c d : Nat) :=\n  mask r a b c &&& mask r a b d &&& mask r a c d &&& mask r b c d\ndef nbr (r : Rows) (a b c d x : Nat) :=\n  mask r a b x &&& mask r a c x &&& mask r a d x &&&\n  mask r b c x &&& mask r b d x &&& mask r c d x\ndef joint (r : Rows) (a b c d x y : Nat) :=\n  mask r a x y &&& mask r b x y &&& mask r c x y &&& mask r d x y\ndef above (v x : Nat) := v ^^^ (v &&& through x)\n\ndef fan {α : Type} (f : Nat → α → Bool) : List (Nat × α) → Nat → Bool\n  | [], v => v == 0\n  | (i,w)::rest, v => f i w && fan f rest (v ^^^ 2^i)\n\ntheorem fan_ok {α : Type} {f : Nat → α → Bool} {xs : List (Nat × α)} {v i : Nat}\n    (live : v.testBit i = true) (pass : fan f xs v = true) : ∃ w, f i w = true := by\n  induction xs generalizing v with\n  | nil =>\n    have hv : v=0 := by simpa [fan] using pass\n    simp [hv] at live\n  | cons head rest ih =>\n    rcases head with ⟨k,w⟩\n    simp only [fan,Bool.and_eq_true] at pass\n    by_cases e : k=i\n    · subst k\n      exact ⟨w,pass.1⟩\n    · exact ih (v:=v ^^^ 2^k) (by simp [live,e]) pass.2\n\n\n/-- Broadcast a word 2^n times at period p. -/\ndef tile (p v : Nat) : Nat → Nat\n  | 0 => v\n  | k+1 =>\n    let a := tile p v k\n    a ||| (a <<< (p*2^k))\n\ntheorem tiled {p v n i j : Nat} (b : v.testBit j=true) (h : i<2^n) :\n    (tile p v n).testBit (p*i+j)=true := by\n  induction n generalizing i with\n  | zero => simp at h; simp [tile,h,b]\n  | succ k ih =>\n    rw [tile,Nat.testBit_or,Bool.or_eq_true]\n    by_cases a : i<2^k\n    · exact Or.inl (ih a)\n    right\n    have z := Nat.mul_le_mul_left p (show 2^k≤i by omega)\n    rw [Nat.testBit_shiftLeft]\n    have lt : i-2^k<2^k := by rw [Nat.pow_succ] at h; omega\n    have u := ih lt\n    rw [Nat.mul_sub] at u\n    simpa [show p*i+j≥p*2^k by omega,show p*i+j-p*2^k=p*i-p*2^k+j by omega] using u\n\ndef rectangle (Y Z : Nat) :=\n  let diag := tile 1023 Y 9 &&& tile 1024 1 14\n  tile 1 (diag <<< 1) 9 &&& tile 1023 Z 9\n\n\ntheorem marked {Y Z b y z : Nat} (idOK : b<32)\n    (hy : Y.testBit (524288*b+y)=true) (hz : Z.testBit (524288*b+z)=true)\n    (lt : y<z) (bound : z<512) : (rectangle Y Z).testBit (524288*b+1023*y+z)=true := by\n  have yp : y<2^9 := by omega\n  have s := tiled (p:=1023) hy yp\n  rw [show 1023*y+(524288*b+y)=524288*b+1024*y by omega] at s\n  have t := tiled (p:=1024) (v:=1) (j:=0) (by decide) (show 512*b+y<2^14 by omega)\n  rw [show 1024*(512*b+y)+0=524288*b+1024*y by omega] at t\n  have d : ((tile 1023 Y 9 &&& tile 1024 1 14) <<< 1).testBit (524288*b+1024*y+1) = true := by\n    simp [Nat.testBit_shiftLeft,s,t]\n  have f := tiled (p:=1) d (show z-y-1<2^9 by omega)\n  rw [show 1*(z-y-1)+(524288*b+1024*y+1)=524288*b+1023*y+z by omega] at f\n  rw [rectangle,Nat.testBit_and,Bool.and_eq_true]\n  refine ⟨f,?_⟩\n  rw [show 524288*b+1023*y+z=1023*y+(524288*b+z) by omega]\n  exact tiled hz yp\n\ndef disjoint (E Y Z : Nat) : Bool :=\n  let R := rectangle Y Z\n  (R &&& E) == R\n\ntheorem emptyRect {E Y Z b y z : Nat} (idOK : b<32)\n    (sq : disjoint E Y Z = true) (hy : Y.testBit (524288*b+y)=true) (hz : Z.testBit (524288*b+z)=true)\n    (lt : y<z) (bound : z<512) (link : E.testBit (524288*b+1023*y+z)=false) : False := by\n  have u : rectangle Y Z &&& E = rectangle Y Z := beq_iff_eq.mp sq\n  have h := congrArg (fun t : Nat => t.testBit (524288*b+1023*y+z)) u\n  simp [link,marked idOK hy hz lt bound] at h\ndef diff (s t : Nat) := s ^^^ (s &&& t)\n\nprivate theorem remains {v w i : Nat} (h : v.testBit i=true) (k : w.testBit i≠true) :\n    (diff v w).testBit i=true := by\n  have hw : w.testBit i=false := by simpa using k\n  simp [diff,h,hw]\n\nprivate theorem top {v x i : Nat} (h : v.testBit i = true) (g : x<i) :\n    (above v x).testBit i = true := by\n  simp [above,through,h,show ¬i<x+1 by omega]\n\nabbrev Cut := Nat × Nat × Bool × Nat\nabbrev Plan := List (Nat × Nat)\n\ndef close (E : Nat) (h n : Nat) : List Cut → (Nat → Nat) → Bool\n  | [], _ => false\n  | (i,j,back,w)::rest, D =>\n    (h<i) && (i<j) && (j≤n) &&\n    (if back then disjoint E (diff (D i) w) (D j)\n     else disjoint E (D i) (diff (D j) w)) &&\n    (w == 0 || close E h n rest (fun k => if k == (if back then i else j) then w else D k))\n\ntheorem close_sound {E b : Nat} (idOK : b<32) {D m : Nat → Nat} {h n : Nat} {cs : List Cut}\n    (inc : ∀ i j, h<i → i<j → j≤n → m i < m j)\n    (bounded : ∀ i, i≤n → m i<512)\n    (compatible : ∀ i j, h<i → i<j → j≤n → E.testBit (524288*b+1023*m i+m j) = false)\n    (dom : ∀ i, h<i → i≤n → (D i).testBit (524288*b+m i)=true)\n    (done : close E h n cs D = true) : False := by\n  induction cs generalizing D with\n  | nil => simp [close] at done\n  | cons c rest ih =>\n    rcases c with ⟨i,j,back,w⟩\n    simp only [close,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at done\n    obtain ⟨⟨⟨⟨hi,ij⟩,jn⟩,sq⟩,more⟩ := done\n    have hy := dom i hi (by omega)\n    have hz := dom j (by omega) jn\n    have e := compatible i j hi ij jn\n    have g := inc i j hi ij jn\n    have hit : w.testBit (524288*b+m (if back then i else j)) = true := by\n      cases back <;> simp only [Bool.false_eq_true,↓reduceIte] at sq ⊢\n      · apply Classical.byContradiction\n        intro hn\n        exact emptyRect idOK sq hy (remains hz hn) g (bounded j jn) e\n      · apply Classical.byContradiction\n        intro hn\n        exact emptyRect idOK sq (remains hy hn) hz g (bounded j jn) e\n    rcases more with eq | tail\n    · simp [eq] at hit\n    refine ih ?_ tail\n    intro k hk kn\n    by_cases eq : k = (if back then i else j)\n    · rw [if_pos eq,eq]\n      exact hit\n    · rw [if_neg eq]\n      exact dom k hk kn\n#print axioms close_sound\n\ndef unroll (B : Nat → Nat) (b c : Nat) :=\n  (2^1024-1) ^^^ ((B b >>> (1024*c)) <<< c)\n\ndef pair (B : Nat → Nat) (a b : Nat) := B (b-a) <<< (1024*a)\n\ntheorem live_pair {B : Nat → Nat} {a b y z : Nat}\n    (ay : a<y) (yz : y<z) (bd : z<1024)\n    (h : ok (unroll B) a b y z = true) :\n    (pair B a b).testBit (1023*y+z)=false := by\n  have lt : z-a<1024 := by omega\n  have lo : z-a≥y-a := by omega\n  simp only [ok,unroll,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true lt,\n    Nat.testBit_shiftLeft,decide_eq_true lo,Bool.true_and,Nat.testBit_shiftRight] at h\n  have idx : 1023*y+z-1024*a=1024*(y-a)+(z-a-(y-a)) := by omega\n  simp [pair, Nat.testBit_shiftLeft,idx,show 1023*y+z≥1024*a by omega]\n  simpa using h\n\ndef forbid (B : Nat → Nat) (a b c d x : Nat) :=\n  pair B a b ||| pair B a c ||| pair B a d ||| pair B a x |||\n  pair B b c ||| pair B b d ||| pair B b x ||| pair B c d ||| pair B c x ||| pair B d x\n\n\ndef initU (V : Nat) (r : Rows) (a b c d x : Nat) :=\n  (above (V &&& nbr r a b c d x) x) >>> d\n\ndef pass (plan : Plan) (cuts : List Cut) (T F : Nat) (B : Nat → Nat) (a b c d s : Nat) : Bool :=\n  let r := unroll B\n  let V := above (seed r a b c d &&& through (8*s)) d\n  fan (fun x k =>\n    let U := initU V r a b c d x\n    let E := forbid B a b c d x >>> (1024*d)\n    let S := (F >>> (524288*k)) &&& (2^524288-1)\n    (k<32) && (((T >>> (524288*k)) &&& U) == U) && ((S &&& E) == S))\n    plan (V &&& through (4*s)) &&\n  close F 4 8 cuts (fun i => T &&& tile 524288 (through (i*s-d)) 5)\n \nprivate theorem mem {r : Rows} {a b c z : Nat} (az : a<z) (hit : ok r a b c z=true) :\n    (mask r a b c).testBit z=true := by\n  simp [mask,Nat.testBit_shiftLeft,show z≥a by omega,show (r (b-a) (c-a)).testBit (z-a)=true from hit]\n\nprivate theorem limit {v x i : Nat} (h : v.testBit i = true) (g : i≤x) :\n    (v &&& through x).testBit i = true := by\n  simp [through,h,show i<x+1 by omega]\ntheorem pass_sound {F T : Nat} {cuts : List Cut} {plan : Plan} {B : Nat → Nat} {s : Nat} (m : Nat → Nat)\n    (bound : ∀ i, i≤8 → m i<1024 ∧ m i-m 3<512)\n    (inc : ∀ i j, i<j → j≤8 → m i<m j)\n    (bd : ∀ i, i≤8 → m i≤i*s)\n    (safe : ∀ i j k l, i<j → j<k → k<l → l≤8 → ok (unroll B) (m i) (m j) (m k) (m l) = true)\n    (yes : pass plan cuts T F B (m 0) (m 1) (m 2) (m 3) s = true) : False := by\n  let r := unroll B\n  have M (i j k l : Nat) (ij : i<j) (jk : j<k) (kl : k<l) (hl : l≤8) :=\n    mem (inc i l (by omega) hl) (safe i j k l ij jk kl hl)\n  let V := above (seed r (m 0) (m 1) (m 2) (m 3) &&& through (8*s)) (m 3)\n  have vm (i : Nat) (lo : 3<i) (hi : i≤8) : V.testBit (m i) = true := by\n    apply top _ (inc 3 i lo hi)\n    apply limit _ (Nat.le_trans (bd i hi) (Nat.mul_le_mul_right _ hi))\n    simp only [seed,Nat.testBit_and,Bool.and_eq_true]\n    exact ⟨⟨⟨M 0 1 2 i (by decide) (by decide) (by omega) hi,\n      M 0 1 3 i (by decide) (by decide) lo hi⟩,\n      M 0 2 3 i (by decide) (by decide) lo hi⟩,\n      M 1 2 3 i (by decide) (by decide) lo hi⟩\n  let N := fun j => nbr r (m 0) (m 1) (m 2) (m 3) (m j)\n  have edge (j i : Nat) (jlo : 3<j) (ji : j<i) (hi : i≤8) : (N j).testBit (m i)=true := by\n    simp only [N,nbr,Nat.testBit_and,Bool.and_eq_true]\n    exact ⟨⟨⟨⟨⟨M 0 1 j i (by decide) (by omega) ji hi,\n      M 0 2 j i (by decide) (by omega) ji hi⟩,\n      M 0 3 j i (by decide) jlo ji hi⟩,\n      M 1 2 j i (by decide) (by omega) ji hi⟩,\n      M 1 3 j i (by decide) jlo ji hi⟩,\n      M 2 3 j i (by decide) jlo ji hi⟩\n  let U := above (V &&& N 4) (m 4)\n  have um (i : Nat) (lo : 4<i) (hi : i≤8) : U.testBit (m i)=true := by\n    apply top _ (inc 4 i lo hi)\n    simp only [Nat.testBit_and,vm i (by omega) hi,edge 4 i (by decide) lo hi,Bool.and_self]\n\n\n  let E := forbid B (m 0) (m 1) (m 2) (m 3) (m 4)\n  have ad (j i : Nat) (lo : 4<j) (ji : j<i) (hi : i≤8) :\n      E.testBit (1023*m j+m i)=false := by\n    have p (a b : Nat) (ab : a<b) (sb : b≤4) :=\n      live_pair (inc a j (by omega) (by omega)) (inc j i ji hi) (bound i hi).1\n        (safe a b j i ab (by omega) ji hi)\n    simp only [E,forbid,Nat.testBit_or,Bool.or_eq_false_iff]\n    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨p 0 1 (by decide) (by decide),\n      p 0 2 (by decide) (by decide)⟩,\n      p 0 3 (by decide) (by decide)⟩,\n      p 0 4 (by decide) (by decide)⟩,\n      p 1 2 (by decide) (by decide)⟩,\n      p 1 3 (by decide) (by decide)⟩,\n      p 1 4 (by decide) (by decide)⟩,\n      p 2 3 (by decide) (by decide)⟩,\n      p 2 4 (by decide) (by decide)⟩,\n      p 3 4 (by decide) (by decide)⟩\n\n  unfold pass at yes\n  obtain ⟨allX,cov⟩ := Bool.and_eq_true_iff.mp yes\n  obtain ⟨k,ok⟩ := fan_ok (limit (vm 4 (by decide) (by decide)) (bd 4 (by decide))) allX\n  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok\n  obtain ⟨⟨cap,memU⟩,sub⟩ := ok\n  refine close_sound (m:=fun i => m i - m 3) cap ?_ (fun i hi => (bound i hi).2) ?_ ?_ cov\n  · intro i j lo ij hi\n    have := inc 3 i (by omega) (by omega)\n    have := inc i j ij hi\n    omega\n  · intro i j lo ij hi\n    have := inc 3 i (by omega) (by omega)\n    have := inc i j ij hi\n    let t := 1023*(m i-m 3)+(m j-m 3)\n    have small : t<524288 := by\n      have := (bound i (by omega)).2\n      have := (bound j hi).2\n      unfold t\n      omega\n    have off : 1024*m 3+t=1023*m i+m j := by unfold t; omega\n    have live : (forbid B (m 0) (m 1) (m 2) (m 3) (m 4)).testBit (1024*m 3+t)=false := by\n      rw [off]\n      exact ad i j lo ij hi\n    have p := congrArg (fun v : Nat => v.testBit t) sub\n    simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true small,\n      Bool.and_true,Nat.testBit_shiftRight,live,Bool.and_false] at p\n    rw [Nat.add_assoc]\n    exact p.symm\n  · intro i lo hi\n    have := inc 3 i (by omega) hi\n    have su : (initU V r (m 0) (m 1) (m 2) (m 3) (m 4)).testBit (m i-m 3)=true := by\n      rw [initU,Nat.testBit_shiftRight,Nat.add_sub_of_le (by omega : m 3 ≤ m i)]\n      exact um i lo hi\n    have p := congrArg (fun v : Nat => v.testBit (m i-m 3)) memU\n    change ((T >>> (524288*k)) &&& initU V r (m 0) (m 1) (m 2) (m 3) (m 4)).testBit\n      (m i-m 3) = _ at p\n    simp only [Nat.testBit_and,Nat.testBit_shiftRight,su,Bool.and_true] at p\n    rw [Nat.testBit_and,Bool.and_eq_true]\n    refine ⟨p.trans su,tiled ?_ cap⟩\n    rw [through,Nat.testBit_two_pow_sub_one]\n    exact decide_eq_true (by have := bd i hi; omega)\n#print axioms pass_sound\n")
print("set_option maxRecDepth 30000\nset_option maxHeartbeats 40000000")
def balanced(s):
    if len(s)==1:return s[0]
    k=len(s)//2
    return f"({balanced(s[:k])} ||| {balanced(s[k:])})"
bs=sorted({b for b,c in r})
for b in bs:
    words=[]
    for c,v in sorted((c,t) for (a,c),t in r.items() if b==a):
        assert (v>>c)<<c==v and v.bit_length()<=809
        words.append(f"(({hex(v>>c)}:Nat) <<< {1024*c})")
    print(f'def block{b} : Nat := '+balanced(words))
def group(bs):
    if len(bs)==1:return f"(if n == {bs[0]} then block{bs[0]} else 0)"
    k=len(bs)//2
    return f"(if Nat.ble n {bs[k-1]} then {group(bs[:k])} else {group(bs[k:])})"
print('def blocks (n : Nat) : Nat := '+group(bs))
print('def table := unroll blocks')

com=((5,6,False),(6,7,True),(5,6,True),(5,7,False),(6,7,True),(5,6,True),(6,7,False),(5,7,False),(7,8,False))
v=seed(r)
xs=list(enum(v&((1<<405)-1)))
assert len(xs)==26
print('def plan : Plan := ['+','.join(f'({x},{k})' for k,x in enumerate(xs))+']')
def packed(arr):
    if not any(arr):return '0'
    return balanced([f'(({hex(t>>303)}:Nat) <<< {524288*k})' for k,t in enumerate(arr) if t])
print('def packedU : Nat := '+packed([v&adj(r,P,x) for x in xs]))
print('def packedE : Nat := '+balanced([f'(((forbid blocks 0 101 102 303 {x} >>> (1024*303)) &&& (2^524288-1)) <<< {524288*k})' for k,x in enumerate(xs)]))
openX={x:{i:v&adj(r,P,x)&((1<<(101*i+1))-1) for i in range(5,9)} for x in xs}
cs=[];acc=0;seen=set();visits=set();rr=0
for j,(i,k,back) in enumerate(com):
    for x,D in openX.items():
        new=0
        for y in enum(D[i]):
            w=adj(r,P+[x],y)&D[k]
            if back:
                if w:new|=1<<y
            else:new|=w
        for y in enum(D[i] if not back else D[i]&~new):
            rr+=1
            visits.add((x,y))
            for z in enum(D[k] if back else D[k]&~new):
                if z>y:
                    acc+=1
                    seen.add((x,y,z))
        D[i if back else k]=new
    arr=[openX[x][i if back else k] for x in xs]

    print(i,k,back,'live target domains',sum(bool(t) for t in arr),'pair memberships',acc,'distinct triples',len(seen),'rows',rr,file=sys.stderr)
    print(f'def words{j} : Nat := '+packed(arr))
    cs.append(f'({i},{k},{str(back).lower()},words{j})')
assert not any(arr)
assert (acc,len(seen),rr)==(1943,1695,400)
assert (1,2,11) not in cutshape(r)
print('def cuts : List Cut := ['+','.join(cs)+']')
print("theorem checked : pass plan cuts packedU packedE blocks 0 101 102 303 101 = true := by decide +kernel")
print("#print axioms checked")
print("def ex8 (i : Nat) : Nat :=\n  match i with\n  | 0 => 0 | 1 => 101 | 2 => 102 | 3 => 303\n  | 4 => 329 | 5 => 330 | 6 => 522 | _ => 586\n\ntheorem control :\n    (∀ i : Fin 8, ex8 i.val ≤ 101*i.val) ∧\n    (∀ i j : Fin 8, i.val<j.val → ex8 i.val < ex8 j.val) ∧\n    (∀ i j k l : Fin 8, i.val<j.val → j.val<k.val → k.val<l.val →\n       ok table (ex8 i.val) (ex8 j.val) (ex8 k.val) (ex8 l.val) = true) := by decide +kernel\n#print axioms control\ntheorem no_nine {r : Rows}\n    (supports : ∀ a b c d, a<b → b<c → c<d → d≤808 →\n      ok r a b c d = true → ok table a b c d = true)\n    (m : Nat → Nat)\n    (pre : m 0=0 ∧ m 1=101 ∧ m 2=102 ∧ m 3=303)\n    (inc : ∀ i j, i<j → j≤8 → m i<m j)\n    (bd : ∀ i, i≤8 → m i≤101*i)\n    (good : ∀ i j k l, i<j → j<k → k<l → l≤8 → ok r (m i) (m j) (m k) (m l) = true) :\n    False := by\n  apply pass_sound (plan:=plan) (cuts:=cuts) (T:=packedU) (F:=packedE) (B:=blocks) (s:=101) m _ inc\n  · intro i hi\n    rw [Nat.mul_comm]\n    exact bd i hi\n  · intro i j k l ij jk kl hl\n    exact supports _ _ _ _ (inc i j ij (by omega)) (inc j k jk (by omega)) (inc k l kl hl)\n      (by have := bd l hl; omega) (good i j k l ij jk kl hl)\n  · rw [pre.1,pre.2.1,pre.2.2.1,pre.2.2.2]\n    exact checked\n  · intro i hi\n    have := bd i hi\n    have := pre.2.2.2\n    omega\n#print axioms no_nine\n")
print("\n/-- Against this table the relaxation that uses only quartets containing\ntwo of the four initial positions admits nine offsets. -/\ndef weak9 (i : Nat) : Nat :=\n  match i with\n  | 0 => 0 | 1 => 101 | 2 => 102 | 3 => 303\n  | 4 => 329 | 5 => 330 | 6 => 489 | 7 => 555 | _ => 586\n\ntheorem anchors_four_insufficient :\n    (∀ i : Fin 9, weak9 i.val ≤ 101*i.val) ∧\n    (∀ i j : Fin 9, i.val<j.val → weak9 i.val < weak9 j.val) ∧\n    (∀ i j k l : Fin 9, i.val<j.val → j.val<k.val → k.val<l.val → j.val<4 →\n       ok table (weak9 i.val) (weak9 j.val) (weak9 k.val) (weak9 l.val) = true) ∧\n    ok table 0 329 330 555 = false := by decide +kernel\n#print axioms anchors_four_insufficient\n\ntheorem realizable :\n    49+120*0=7^2 ∧ 49+120*1=13^2 ∧ 49+120*2=17^2 ∧ 49+120*11=37^2 ∧\n    ok table 0 1 2 11 = true := by decide +kernel\n#print axioms realizable\n\ntheorem no_twenty_one {r : Rows}\n    (supports : ∀ a b c d, a<b → b<c → c<d → d≤808 →\n      ok r a b c d = true → ok table a b c d = true)\n    (m : Nat → Nat)\n    (pre : m 0=0 ∧ m 1=101 ∧ m 2=102 ∧ m 3=303)\n    (inc : ∀ i j, i<j → j≤20 → m i<m j)\n    (bd : ∀ i, i≤20 → m i≤101*i)\n    (good : ∀ i j k l, i<j → j<k → k<l → l≤8 → ok r (m i) (m j) (m k) (m l) = true) :\n    False :=\n  no_nine supports m pre\n    (fun i j ij h => inc i j ij (by omega))\n    (fun i h => bd i (by omega))\n    good\n#print axioms no_twenty_one\nend CollectiveArc\nend StrongRudin.Search")

