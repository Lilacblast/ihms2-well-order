import IHMS2Bounds.IndexOrder
namespace IHMS2.Public
open Columns Copies Certificate
variable {M : Rows} {L R T S : Matrix} {p n k i j b s r d t x y h u w m : Nat}
variable {A B C D X Y Z : Option Matrix}

theorem appendLess (l : MatLT L T) (b : T.length ≤ L.length) (D : Matrix) :
    MatLT (L ++ D) T := by
  induction l with
  | shorter => simp at b
  | first a => exact .first a
  | rest _ ih => exact .rest (ih (Nat.le_of_succ_le_succ b))

theorem outputExtend (v : i ≤ j) (M : Rows) (h p s r) :
    ∃ D, output M h p s r j = output M h p s r i ++ D := by
  have le := Nat.mul_le_mul_right (p-r) v
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le le
  unfold output
  rw [e,colsAdd,← List.append_assoc]
  exact ⟨_,rfl⟩

theorem crossing (hit : ∃ j, ¬ MatLT (output M h p s r j) T)
    (rp : r < p) (long : T.length < p + k * (p-r)) :
    MatLT T (output M h p s r k) := by
  have len : T.length < (output M h p s r k).length := by
    simpa only [output,List.length_append,colsSize] using long
  rcases matTri T (output M h p s r k) with l|l|l
  · exact l
  · rw [l] at len;omega
  obtain ⟨j,a⟩ := hit
  apply False.elim;apply a
  rcases Nat.lt_or_ge j k with e|e
  · exact matTrans (outputIncreasing e rp _ _ _) l
  obtain ⟨D,d⟩ := outputExtend e M h p s r
  rw [d];exact appendLess l (Nat.le_of_lt len) _

theorem FS.beyond (b : Standard (some T)) (lt : MatLT T L)
    (a : Legal L) (f : Bounded L) (v : LimitAt (some L))
    (step : FS (some L) k B) (long : T.length ≤ k) : Earlier (some T) B := by
  cases step with
  | zero => exact False.elim (v.nonzero rfl)
  | @expand _ p _ _ len t =>
    cases t with
    | pop z =>
      obtain ⟨j,e⟩ := v.active len
      exact False.elim (Nat.ne_of_gt e (z _))
    | copy h s r act d pick =>
      have rp := ((pickIn d pick).1.candidate ((a p (by omega)).canon h) d).1
      have := Nat.le_mul_of_pos_right k (Nat.sub_pos_of_lt rp)
      apply crossing _ rp (by omega)
      obtain ⟨j,S,u,z⟩ := universal b.domain.2.1 L a f lt
      have eq := Option.some.inj (u.unique (.expand len (.copy h s r act d pick)))
      exact ⟨j,eq ▸ z⟩

theorem FS.uniform (a : Standard A) (b : Standard (some T)) (v : LimitAt A)
    (lt : Earlier (some T) A) (step : FS A k B) (len : T.length ≤ k) (rowsT : Below k T) :
    Earlier (some T) B := by
  cases A with
  | none =>
    rw [step.unique (.limit k)]
    exact topAbove b.domain.1 rowsT
  | some L => exact step.beyond b lt a.domain.1 (stdBounded a) v len

#print axioms appendLess
#print axioms outputExtend
#print axioms crossing
#print axioms FS.beyond
#print axioms FS.uniform
end IHMS2.Public
