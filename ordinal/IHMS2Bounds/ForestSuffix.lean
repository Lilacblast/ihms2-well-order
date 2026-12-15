import IHMS2Bounds.ForestFactor
namespace IHMS2.Forest
open Columns Copies Spine Certificate Routes
variable {A B C : Matrix} {xs : List Matrix} {i : Nat}

theorem tailLex (g : Sorted (A::xs)) : List.Lex MatLT xs (A::xs) := by
  induction xs generalizing A with
  | nil => exact .nil
  | cons B xs ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp g
    rcases (matTri _ _).resolve_left (a B List.mem_cons_self) with rfl|l
    · exact .cons (ih b)
    exact .rel l

theorem suffixAtRoot (a : Std A) (l : i < A.length) (z : rows A 0 i = 0) :
    Std (A.drop i) ∧ ¬ MatLT A (A.drop i) := by
  obtain ⟨xs,t,s,rfl⟩ := factor a
  clear a
  induction xs generalizing i with
  | nil => simp at l
  | cons B xs ih =>
    rcases Nat.eq_zero_or_pos i with rfl|p
    · rw [List.drop_zero];exact ⟨assemble t s,matIrrefl⟩
    rw [List.flatten_cons] at z l ⊢
    have ge : B.length ≤ i := by
      apply Nat.le_of_not_gt;intro h
      rw [preRows h] at z
      exact Nat.ne_of_gt (t.head.single i p h) z
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ge
    rw [postRows] at z
    rw [List.length_append] at l
    obtain ⟨v,u⟩ := ih t.tail (List.pairwise_cons.mp s).2 (by omega) z
    rw [← List.drop_drop,List.drop_left]
    exact ⟨v,fun q => u (matTrans (lexFlatten (tailLex s) t.tail t) q)⟩

theorem suffixBound (a : Std (A ++ B)) (l : B ≠ []) (z : rows B 0 0 = 0) :
    ¬ MatLT (A ++ B) B := by
  have u := List.length_pos_iff.mpr l
  have b := suffixAtRoot a (i:=A.length) (by rw [List.length_append];omega)
    (by simpa using (postRows A B 0 0).trans z)
  rw [List.drop_left] at b;exact b.2

#print axioms suffixAtRoot
end IHMS2.Forest
