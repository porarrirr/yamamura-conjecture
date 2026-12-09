from check_p29_orbit_parity import P,F,table
expected={(8,3):[],(8,4):[(20,25,1),(20,25,10),(20,25,24)],
 (26,3):[(3,4,14),(15,2,28),(15,6,25),(15,13,0),(15,13,8),(15,13,26)],
 (26,4):[(3,4,27),(3,23,16),(15,2,17),(15,6,18)]}
for m in (8,26):
 for e in (3,4):
  t=table(m,F[m][0],7,4,e)
  actual=[(k//P**2,k//P%P,k%P) for k,v in enumerate(t) if v==4]
  assert actual==expected[m,e]
  if e==3:
   assert all((m*P**3+r*P**2+s*P+u)%7!=0 for r,s,u in actual)
  print(m,e,'v=3',t.count(3),'v>=4',actual)
# The third-digit unresolved cells for e=2 cannot have order 7 dividing n.
for m in (8,26):
 t=table(m,F[m][0],7,3,2)
 assert all((m*P**2+k)%7!=0 for k,v in enumerate(t) if v==3)
print('four complete 29^3 arrays =',4*P**3)
