import json,sys
rows, _ = json.load(open(sys.argv[1]))
D=sorted((b*1024+c,t) for b,c,t in rows)+[(1024**2,0)]
print('import ForwardFan')
print('namespace StrongRudin.Search.ForwardDegree')
print('set_option maxRecDepth 30000')
print('set_option maxHeartbeats 20000000')
print('set_option Elab.async false')
def spec(i,j):
    if i == j:
        k,v=D[i]
        return '([] : List Nat)' if not v else f'[{k}]'
    h=(i+j)//2
    return f'({spec(i,h)} ++ {spec(h+1,j)})'
def prove(i,j,shortcut,indent):
    if shortcut and 5<=j-i<=10:
        return f'{indent}exact chunk_support_{i} n nz\n'
    if i == j:
        k,v=D[i]
        if not v: return f'{indent}simp at nz\n'
        return f'{indent}by_cases h : n={k}\n{indent}· simp [h]\n{indent}· simp [h] at nz\n'
    h=(i+j)//2
    return (f'{indent}split at nz\n{indent}· apply List.mem_append.mpr\n{indent}  apply Or.inl\n'+prove(i,h,True,indent+'  ')+
            f'{indent}· apply List.mem_append.mpr\n{indent}  apply Or.inr\n'+prove(h+1,j,True,indent+'  '))
def chunks(i,j):
    if i==j: return
    h=(i+j)//2
    chunks(i,h); chunks(h+1,j)
    if 5<=j-i<=10:
        print(f'private theorem chunk_support_{i} (n : Nat) (nz : chunk{i} n ≠ 0) : n ∈ {spec(i,j)} := by')
        print(f'  unfold chunk{i} at nz')
        print(prove(i,j,False,'  '),end='')
chunks(0,len(D)-1)
print(f'def required : List Nat := {spec(0,len(D)-1)}')
print('theorem sparse_support (n : Nat) (nz : sparse n ≠ 0) : n ∈ required := by')
print('  unfold required')
print('  unfold sparse at nz')
print(prove(0,len(D)-1,False,'  '),end='')
print('#print axioms sparse_support')
print('end StrongRudin.Search.ForwardDegree')
