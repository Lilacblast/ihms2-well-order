import IHMS2Bounds.ReturnWalk
namespace IHMS2.Ridge
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem addBelow (g : Tree V) (w : 1 < V.length) (l : MatLT A V) :
    MatLT (A ++ [zero]) V := by
  by_cases b : A = []
  · subst A
    have y : SameUntil (rows [zero]) (rows V) 1 := by
      intro i t j
      obtain rfl : i = 0 := by omega
      exact (starts g.std.domain.1 j).symm
    have e := prefixLen w y
    rw [rowsCols] at e
    exact e
  simpa using attachLess (C:=[zero]) l b g.single rfl []

theorem floorTwo (g : Hinge V t) (l : 2 ≤ t)
    (a : Std A) (w : MatLT A (apex V t)) :
    Std (graft V t A ++ [liftRow 2 zero]) := by
  rcases Nat.eq_or_lt_of_le l with h|h
  · subst t
    have b := g.standard (addZero a) (addBelow g.tree (by rw [apexLen];have := g.pos;omega) w)
    simpa [graft,liftWord,List.append_assoc] using b
  cases t with
  | zero => omega
  | succ t =>
    exact bareTip (lowerHinge (notchHinge g (by omega) a w) (by decide) (by omega))

theorem lastMounted {Y' : Matrix} (y : Tree Y') (V) (l : 2 ≤ t) (A) :
    LastAt (graft (mount V Y') t A) V.length 1 := by
  have q := List.length_pos_iff.mpr y.ne
  have i : V.length < (mount V Y').length := by rw [mountLen];omega
  refine ⟨by simp [graft];omega,?_,?_⟩
  · rw [graft,preRows i,← Nat.add_zero V.length,mountRow V q,starts y.std.domain.1]
    rfl
  intro x u w
  rcases Nat.lt_or_ge x (mount V Y').length with m|m
  · rw [graft,preRows m]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt u)
    rw [mountLen] at m
    rw [mountRow _ (by omega)]
    have := y.single j (by omega) (by omega)
    simp [ones];omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le m
  rw [graft,List.length_append,liftLen] at w
  rw [slotCell _ _ (by omega)]
  simp [inc];omega

theorem repeatRight (a : Std (V ++ A ++ [liftRow 2 zero]))
    (u : LastAt (V ++ A) V.length 1) : Std (V ++ A ++ A) := by
  have f := repeatSuffix a u
  rw [List.length_append,Nat.add_sub_cancel_left] at f
  have h : cols (rows (V ++ A)) V.length A.length = A := by
    simpa only [rowsDrop,rowsCols] using
      (show cols (rows (V ++ A)) V.length A.length =
        cols (drop (rows (V ++ A)) V.length) 0 A.length by simp [cols,drop])
  rwa [h] at f

#print axioms floorTwo
#print axioms repeatRight
end IHMS2.Ridge
