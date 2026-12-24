"""Mutation tests: each case changes one place of a file; the check must then fail.
Run from the Lake project root: python <this folder>/gen/mutate.py   (prints to the screen; the temporary file is removed)"""
import os, subprocess, sys
here=os.path.dirname(os.path.abspath(__file__)); top=os.path.dirname(here)
cases=[
 ('AllCommittees','{2, 5}, {2}]\n\n/-- The profile after','{2, 5}, {3}]\n\n/-- The profile after','first profile, ballot c becomes d (before)'),
 ('AllCommittees','![{0, 1, 2}, {0}','![{0, 1}, {0}','first profile, c not added'),
 ('AllCommittees','![{0, 1}, {0, 1}, {0, 1}, {2}, {0, 2}, {2, 3}, {1, 5}','![{0, 1}, {0, 1}, {1}, {2}, {0, 2}, {2, 3}, {1, 5}','second profile, one ballot ab becomes b (before)'),
 ('NoRule','{cs, cv}, {cs, cv, ce 0}','{cs, cv}, {cs, cv}','family, e 0 dropped from one ballot'),
 ('NoRule','| Sum.inr (Sum.inl _) => {cy}\n','| Sum.inr (Sum.inl _) => {cy, cv}\n','family, the ballots {y} become {y,v}'),
 ('NoRule','(hn : 3 * q + 2 * k \u2264 Fintype.card V + 3) :\n    \u2203','(hn : 3 * q + 2 * k \u2264 Fintype.card V + 4) :\n    \u2203','family, one voter fewer'),
 ('RuleV','Fintype.card V + 5 \u2264 2 * k + 3 * q) {x','Fintype.card V + 4 \u2264 2 * k + 3 * q) {x','range of the walk, one voter more'),
 ('LockRule','(hn : Fintype.card V \u2264 q * k)','(hn : Fintype.card V \u2264 q * k + 1)','two candidates left out, one voter more'),
]
bad=0
for f,a,b,what in cases:
    s=open(os.path.join(top,f+'.lean'),encoding='utf8').read()
    assert s.count(a)==1,(f,what,s.count(a))
    p=os.path.join(top,'MutTmp.lean'); open(p,'w',encoding='utf8',newline='\n').write(s.replace(a,b))
    r=subprocess.run(['lake','env','lean','-j2',os.path.relpath(p)],capture_output=True,text=True,encoding='utf8')
    os.remove(p)
    n=r.stdout.count(': error'); x=r.stdout.count('sorryAx')
    ok=r.returncode!=0 and n>0; bad+=not ok
    print(f'{f}: {what}: exit {r.returncode}, {n} errors, {x} axiom lines with sorryAx:','breaks as it must' if ok else 'DOES NOT BREAK'); sys.stdout.flush()
sys.exit(bad)
