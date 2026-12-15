import IHMS2Bounds.Bachmann
namespace IHMS2.Routes
open Columns Copies Certificate
variable {M N : Rows} {A B C D E L R S T U V X Y Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
structure Choice (A T : Matrix) (i : Nat) (B : Matrix) : Prop where
  above : MatLT T A
  step : Public.FS (some A) i (some B)
  high : ¬ MatLT B T
  first : ∀ j C, Public.FS (some A) j (some C) → ¬MatLT C T → i ≤ j

theorem Choice.move (q : Choice A T i B) : Move A B :=
  ⟨(fun e => by have v := q.above;rw [e] at v;cases v),i,q.step⟩

theorem Choice.unique (a : Choice A T i B) (b : Choice A T j C) : i = j ∧ B = C := by
  obtain rfl := Nat.le_antisymm (a.first _ _ b.step b.high) (b.first _ _ a.step a.high)
  exact ⟨rfl,Option.some.inj (a.step.unique b.step)⟩

theorem pick (g : Valid n A) (a : MatLT T A) (w : Reaches A T) :
    ∃ i B, Choice A T i B := by
  have hit : ∃ i B, Public.FS (some A) i (some B) ∧ ¬ MatLT B T := by
    obtain ⟨k,r⟩ := w
    cases r with
    | stay => exact False.elim (matIrrefl a)
    | go t u =>
      have ne := Reaches.noninc ⟨_,u⟩ (t.valid g)
      obtain ⟨_,i,f⟩ := t
      exact ⟨_,_,f,ne⟩
  obtain ⟨i,⟨B,f,h⟩,z⟩ := leastWitness hit
  exact ⟨i,B,a,f,h,fun j C u t => z j ⟨C,u,t⟩⟩

theorem Walk.through (w : Walk A k T) (g : Valid n A) (p : B <+: A)
    (v : ¬ MatLT B T) :
    ∃ i j, Walk A i B ∧ Walk B j T ∧ i+j = k := by
  induction w with
  | stay =>
    obtain rfl := ascentEq v (preNoninc p)
    exact ⟨0,0,.stay _,.stay _,rfl⟩
  | @go A C T k t w ih =>
    by_cases e : B = A
    · subst B;exact ⟨0,_,.stay _,.go t w,by omega⟩
    obtain ⟨i,j,l,r,sum⟩ := ih (t.valid g) (t.keeps p e) v
    exact ⟨i+1,j,.go t l,r,by omega⟩

theorem Choice.forced (q : Choice A T i B) (g : Valid n A) (w : Walk A k T) :
    ∃ u v, 0 < u ∧ Walk A u B ∧ Walk B v T ∧ u+v = k := by
  cases w with
  | stay => exact False.elim (matIrrefl q.above)
  | @go _ C _ k t w =>
    have m := t.valid g
    have hi := Reaches.noninc ⟨_,w⟩ m
    obtain ⟨e,j,f⟩ := t
    have p := FS.nested q.step f (q.first _ _ f hi)
    obtain ⟨u,v,l,r,sum⟩ := w.through m p q.high
    exact ⟨u+1,v,by omega,.go ⟨e,j,f⟩ l,r,by omega⟩

theorem Choice.leaves (q : Choice A T i B) (g : Valid n A) (w : Reaches A T) :
    Reaches B T := by
  obtain ⟨_,_,_,_,r,_⟩ := q.forced g w.choose_spec
  exact ⟨_,r⟩

theorem Choice.index (q : Choice A T i B) (g : Valid n A) : i ≤ T.length-1 := by
  have ne := q.move.1
  obtain ⟨p,l⟩ := Nat.exists_eq_succ_of_ne_zero
    (show A.length ≠ 0 by simpa using ne)
  by_cases z : ¬MatLT (A.take p) T
  · exact Nat.le_trans (q.first _ _ (popLast g l) z) (Nat.zero_le _)
  have t := Classical.byContradiction (p:=MatLT (A.take p) T) z
  have pre : A.take p = cols (rows A) 0 p := by
    have u := colsOfLength l
    rw [colsEnd] at u
    have v := List.prefix_iff_eq_take.mp (show cols (rows A) 0 p <+: A from ⟨_,u⟩)
    rw [colsSize] at v;exact v.symm
  rw [pre] at t
  obtain ⟨j,e,d⟩ := (beforeLast l q.above).resolve_left (fun h => h t)
  have a : Pivot T A p := ⟨e,by omega,j,d⟩
  obtain ⟨k,C,c,u,b,_⟩ := a.extend g l
  have h : ¬MatLT C T := fun f => (fullFailure g q.above u b f).skip i B q.step |> q.high
  have := a.positive g.mountain
  have := q.first k C u h
  omega

#print axioms pick
#print axioms Choice.forced
#print axioms Choice.index
end IHMS2.Routes
