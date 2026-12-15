import IHMS2.StandardOrder

namespace IHMS2.Certificate
open Columns Copies Spine
variable {M N Y : Rows} {L R T S : Matrix} {p n k i j b s r d t x y h u w m : Nat}

def Bounded (L : Matrix) := ∃ n, Below n L

theorem stdBounded (a : Public.Standard (some L)) : Bounded L := by
  obtain ⟨n,_,t⟩ := shapeOf (Public.standardIff.mp a).finite
  exact ⟨n,t⟩

theorem atRow (a : Below n L) (l : i < L.length) (v : n ≤ j) :
    rows L j i = 0 := by
  simp [rows,List.getElem?_eq_getElem l,a _ (List.getElem_mem l) j v]

theorem gap (lt : MatLT L R) :
    (L.length < R.length ∧ SameUntil (rows L) (rows R) L.length) ∨
    ∃ i j, i < L.length ∧ i < R.length ∧ First (rows L) (rows R) i j := by
  rcases splitWords (rows L) (rows R) (min L.length R.length) with a|⟨i,l,j,b⟩
  · rcases Nat.lt_trichotomy L.length R.length with l|l|l
    · exact .inl ⟨l,by rwa [Nat.min_eq_left (Nat.le_of_lt l)] at a⟩
    · rw [Nat.min_eq_left (Nat.le_of_eq l)] at a
      have e := equalLen a
      rw [rowsCols,colsOfLength l.symm] at e
      subst R;exact False.elim (matIrrefl lt)
    rw [Nat.min_eq_right (Nat.le_of_lt l)] at a
    have e := prefixLen l a.flip
    rw [rowsCols,rowsCols] at e
    exact False.elim (matAsym lt e)
  rcases b with f|f
  · exact .inr ⟨i,j,by omega,by omega,f⟩
  have e := firstAt f (a:=R.length) (b:=L.length) (by omega) (by omega)
  rw [rowsCols,rowsCols] at e
  exact False.elim (matAsym lt e)

theorem eraseLast (a : Next M p 0 R) : R = cols M 0 p := by
  cases a with
  | pop => rfl
  | copy => simp [output,cols]

theorem beforeLast (t : R.length = p+1) (lt : MatLT L R) :
    ¬MatLT (cols (rows R) 0 p) L ∨
    ∃ j, p < L.length ∧ First (rows L) (rows R) p j := by
  rcases gap lt with ⟨l,e⟩|⟨i,j,l,r,f⟩
  · left
    rcases Nat.lt_or_eq_of_le (show L.length ≤ p by omega) with z|z
    · have g := prefixLen z e
      rw [rowsCols] at g
      exact matAsym g
    have g := equalLen e
    rw [rowsCols,z] at g
    rw [g];exact matIrrefl
  rcases Nat.lt_or_eq_of_le (show i ≤ p by omega) with z|z
  · have g := firstAt f l z
    rw [rowsCols] at g
    exact .inl (matAsym g)
  subst i;exact .inr ⟨j,l,f⟩

theorem splitTarget (l : p < L.length) :
    ∃ tail, L = cols (rows L) 0 p ++ (fun j => rows L j p) :: tail := by
  have e := colsAdd (rows L) 0 p (L.length-p)
  rw [Nat.add_sub_of_le (Nat.le_of_lt l),rowsCols,Nat.zero_add] at e
  obtain ⟨v,t⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.sub_pos_of_lt l))
  rw [t,stepCols] at e
  exact ⟨_,e⟩

theorem keepsOfTmp (l : p < L.length) (d : First (rows L) M p j)
    (g : Mountain M p) (a : Active h (fun z => M z p))
    (e : dad M h p = some s) (f : Tmp M h p s r)
    (b : j < h ∨ rows L j p + 1 < M j p) :
    MatLT L (output M h p s r 1) := by
  obtain ⟨tail,eq⟩ := splitTarget l
  obtain ⟨t,z⟩ := firstOfTmp g e f (k:=1) (by omega)
  have q := zeroDelta (g.canon h) e f
  have l0 := d.2.2
  have jh : j ≤ h := Nat.le_of_not_gt (fun v => by have : M j p = 0 := a.2 _ v;omega)
  have first : ColLT (fun i => rows L i p)
      (rootCopy h (fun i => M i p) (fun i => M i r)) := by
    refine ⟨j,fun i u => ?_,?_⟩
    · rw [rootCopy,if_pos (by omega)]
      exact d.2.1 i u
    rw [rootCopy];split
    · exact l0
    have : j = h := by omega
    subst j;change rows L h p < M h r;omega
  rw [z,← equalLen d.1]
  conv => lhs;rw [eq]
  exact (samePre _).mpr (.first first)

theorem keepsDifference (l : p < L.length) (d : First (rows L) M p j)
    (g : Mountain M p) (a : Active h (fun z => M z p))
    (e : dad M h p = some s) (f : IsPicked M h p r)
    (b : j < h ∨ rows L j p + 1 < M j p) :
    MatLT L (output M h p s r 1) :=
  keepsOfTmp l d g a e (pickIn e f).1 b

#print axioms gap
#print axioms beforeLast
#print axioms keepsDifference
end IHMS2.Certificate
