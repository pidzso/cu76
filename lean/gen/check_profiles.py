"""Independent exact check of the two profiles with (m,k,n) = (6,4,8), straight from the definitions."""
from itertools import combinations
K,N=4,8
C='abcdef'
def subs(s): 
    s=list(s)
    for r in range(len(s)+1): yield from combinations(s,r)
def JR(A,W): return all(4*sum(c in a and not W&a for a in A)<8 for c in C)
def groups(A):
    for G in subs(range(N)):
        for l in range(1,K+1):
            if K*len(G)>=l*N: yield G,l
def PJR(A,W): return all(len(set.intersection(*[A[v] for v in G]))<l or len(set.union(*[A[v] for v in G])&W)>=l for G,l in groups(A))
def EJR(A,W): return all(len(set.intersection(*[A[v] for v in G]))<l or any(len(A[v]&W)>=l for v in G) for G,l in groups(A))
def PJRp(A,W): return all(not (set.intersection(*[A[v] for v in G])-W) or len(set.union(*[A[v] for v in G])&W)>=l for G,l in groups(A))
def EJRp(A,W): return all(K*sum(c in a and len(a&W)<l for a in A)<l*N for c in set(C)-W for l in range(1,K+1))
def run(ballots,i,X,rules):
    A=[set(b) for b in ballots.split()]; F=[set(a) for a in A]; F[i]|=set(X)
    assert not A[i]&set(X)
    for r in rules:
        b=[''.join(w) for w in combinations(C,K) if r(A,set(w))]; f=[''.join(w) for w in combinations(C,K) if r(F,set(w))]
        assert b and all(set(X)<=set(w) for w in b); bad=[w for w in f if not set(X)<=set(w)]; assert bad
        print(r.__name__,'before',b,'after, without all of',X+':',bad)
run('a a b b cd ce cf c',0,'bc',[JR,PJR,EJR,PJRp])
run('ab ab ab c ac cd bf cef',6,'ac',[EJRp])
