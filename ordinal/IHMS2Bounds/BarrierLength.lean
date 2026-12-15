import IHMS2Bounds.ArrayCeiling

namespace IHMS2.Certificate
open Columns Copies Spine
variable {M N Y : Rows} {L R T S : Matrix} {p n k i j b s r d t x y h u w m : Nat}

theorem extendsPre (A B : Matrix) : ¬MatLT (A ++ B) A := by
  intro t
  have v := (samePre A (M:=B) (N:=[])).mp (by simpa using t)
  cases v

theorem terminalHit (l : T.length = p+1) (g : Legal T)
    (q : Site (rows T) h s p) : Hit T p h := by
  have v := g p (by omega)
  have t := q.legal v
  have e := tightDad v q.near
  have a := tightActive (rows T) h p
  obtain ⟨r,m⟩ := pickExists (t.canon _) a.1
  obtain ⟨tail,b⟩ := outputFirst t e m (k:=1) (by decide)
  have u := unchanged (rows T) h p
  have eq : rootCopy h (fun j => tight (rows T) h p j p)
      (fun j => tight (rows T) h p j r) = fun j => rows T j p := by
    funext j
    rw [rootColumn u t e (pickIn e m)]
    split
    · rfl
    exact q.near.1.upper v _ (by omega)
  rw [eq,equalLen u.pre] at b
  have c := colsOfLength l
  rw [colsEnd] at c
  refine ⟨1,_,.copy h s r a e m,?_⟩
  rw [b,← List.singleton_append,← List.append_assoc,c]
  exact extendsPre T _

theorem Barrier.size (a : Barrier T R) (g : Legal T) :
    2 ≤ R.length ∧ R.length < T.length := by
  obtain ⟨p,h,s,l,q,b,rfl⟩ := a.locate g
  have u := q.near.2.1
  have z : T.length ≠ p+1 := fun t => b (terminalHit t g q)
  rw [upperLength];omega

theorem Barrier.sameLength (a : Barrier T R) (b : Barrier T S) (g : Legal T)
    (l : R.length = S.length) : R = S := by
  obtain ⟨p,h,s,_,q,_,rfl⟩ := a.locate g
  obtain ⟨i,j,r,_,u,_,rfl⟩ := b.locate g
  rw [upperLength,upperLength] at l
  obtain rfl := Nat.succ.inj l
  obtain ⟨rfl,_⟩ := siteUnique q u
  rfl

theorem Barrier.ordered (a : Barrier T R) (b : Barrier T S) (g : Legal T) :
    MatLT R S ↔ S.length < R.length := by
  obtain ⟨p,h,s,_,q,_,rfl⟩ := a.locate g
  obtain ⟨i,j,r,_,u,_,rfl⟩ := b.locate g
  rw [upperLength,upperLength,Nat.succ_lt_succ_iff]
  refine ⟨?_,fun l => upperOrder l _ _ _⟩
  intro lt
  rcases Nat.lt_trichotomy i p with z|z|z
  · exact z
  · subst i;obtain ⟨rfl,_⟩ := siteUnique q u
    exact False.elim (matIrrefl lt)
  exact False.elim (matAsym lt (upperOrder z _ _ _))

theorem barrierAt (g : Legal T) (t : Bounded T) (l : p < T.length) :
    (∃ R, Barrier T R ∧ R.length = p+1) ↔ ¬Pass T p := by
  rw [passIff l (g _ l)]
  constructor
  · rintro ⟨R,b,len⟩ k
    obtain ⟨i,h,s,_,q,v,rfl⟩ := b.locate g
    rw [upperLength] at len
    obtain rfl := Nat.succ.inj len
    exact v (k _ _ q)
  intro neg
  apply Classical.byContradiction;intro no
  apply neg
  intro h s q
  apply Classical.byContradiction;intro bad
  exact no ⟨_,upperBarrier t l (q.legal (g _ l)) bad,upperLength _ _ _⟩

#print axioms terminalHit
#print axioms Barrier.size
#print axioms Barrier.sameLength
#print axioms Barrier.ordered
#print axioms barrierAt
end IHMS2.Certificate
