import IHMS2Bounds.GroundedTips
namespace IHMS2.Sill
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem splitTip {c : Col} (l : MatLT A (V ++ [c])) :
    MatLT A V ∨ A = V ∨ ∃ v R, A = V ++ v :: R ∧ ColLT v c := by
  induction V generalizing A with
  | nil =>
    cases A with
    | nil => exact .inr (.inl rfl)
    | cons x A =>
      cases l with
      | first g => exact .inr (.inr ⟨x,A,rfl,g⟩)
      | rest g => cases g
  | cons y V ih =>
    cases A with
    | nil => exact .inl .shorter
    | cons x A =>
      cases l with
      | first g => exact .inl (.first g)
      | rest g =>
        rcases ih g with b|rfl|⟨v,R,rfl,h⟩
        · exact .inl (.rest b)
        · exact .inr (.inl rfl)
        exact .inr (.inr ⟨v,R,rfl,h⟩)

theorem tipCompare (l : ColLT v (tip t)) : v 0 < t ∨ v 0 = t ∧ v 1 = 0 := by
  obtain ⟨j,d,e⟩ := l
  cases j with
  | zero => exact .inl e
  | succ j =>
    refine .inr ⟨d 0 (Nat.succ_pos _),?_⟩
    cases j with
    | zero => exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ e)
    | succ j => simp [tip,Numbered.mark,ones] at e

theorem shortTip (a : Std A) (q : Tree C) (l : MatLT A C)
    (b : MatLT A (apex V t)) : MatLT A (graft V t C) := by
  have ne : liftWord t C ≠ [] := by simpa [liftWord] using q.ne
  rcases splitTip b with g|rfl|⟨v,R,rfl,u⟩
  · exact extendRight g _
  · exact extend _ _ ne
  apply (samePre V).mpr
  rcases tipCompare u with lo|⟨e,z⟩
  · cases C with
    | nil => contradiction
    | cons x C =>
      exact .first ⟨0,fun _ r => by omega,
        Nat.lt_of_lt_of_le lo (show t ≤ x 0 + t by omega)⟩
  have w : V.length < (V ++ v :: R).length := by simp
  have rd (j) : rows (V ++ v :: R) j V.length = v j := by
    exact postRows V (v::R) j 0
  have eq : anchor (rows (V ++ v::R)) V.length = inc t := by
    funext j
    cases j with
    | zero => exact (rd 0).trans e
    | succ j => exact clearUp (h:=j+1) (a.domain.1 _ w) ((rd 1).trans z) (by omega)
  have hi := suffixShift a q.single l w
  rw [rowsDrop,eq,List.length_append,Nat.add_sub_cancel_left,rowsCols] at hi
  exact hi

#print axioms shortTip
end IHMS2.Sill
