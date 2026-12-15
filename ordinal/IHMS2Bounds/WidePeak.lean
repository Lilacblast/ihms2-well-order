import IHMS2Bounds.WideExtension
namespace IHMS2.Arc
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem wideJoin (V) (b : 2 ≤ v 0) (A) : Wide V 2 (joinV V v A) := by
  refine ⟨List.prefix_append _ _,?_⟩
  intro i t l
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le t
  simp only [joinV,List.length_append,plusSize] at l
  rw [joinCell _ _ (by omega)]
  exact Nat.le_trans b (Nat.le_add_left _ _)

theorem Peak.twice (g : Peak V n v) (b : 2 ≤ v 0) (a : Std A)
    (w : MatLT A (peak V n v)) : Std (joinV V v A ++ [liftRow 2 zero]) := by
  have high : Wide V 2 (peak V n v) := by
    refine ⟨List.prefix_append _ _,?_⟩
    intro i l u
    rw [peakLen] at u
    obtain rfl : i = V.length := by omega
    simpa [atPeak,crest,g.depth] using b
  exact wideExists g.top high (by decide) (g.standard a w) (wideJoin V b A) (g.below a)

theorem stackLast (y : Tree B) (V n) (l : 2 ≤ v 0) (A) :
    LastAt (joinV (stack (n+1) V B) v A) V.length 1 := by
  have q := List.length_pos_iff.mpr y.ne
  have i : V.length < (stack (n+1) V B).length := by rw [stackLen];omega
  refine ⟨by rw [joinV,List.length_append,plusSize];omega,?_,?_⟩
  · rw [joinV,preRows i,← Nat.add_zero V.length,stackRow V q,starts y.std.domain.1]
    simp [ones]
  intro x u w
  rcases Nat.lt_or_ge x (stack (n+1) V B).length with m|m
  · rw [joinV,preRows m]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt u)
    rw [stackLen] at m
    rw [stackRow _ (by omega)]
    have := y.single j (by omega) (by omega)
    simp [ones];omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le m
  rw [joinV,List.length_append,plusSize] at w
  rw [joinCell _ _ (by omega)]
  omega

theorem copyStack (y : Tree B) (g : Peak (stack (n+1) V B) n v) (l : 2 ≤ v 0)
    (a : Std A) (ne : A ≠ []) (w : MatLT A (peak (stack (n+1) V B) n v)) :
    Std (stack (n+1) (joinV (stack (n+1) V B) v A) B ++ [v]) := by
  have z := g.twice l a w
  have u := stackLast y V n l A
  unfold stack joinV at z u
  rw [List.append_assoc V] at z u
  have f := repeatRight z u
  apply takeStd f
  obtain ⟨c,L,rfl⟩ := List.exists_cons_of_ne_nil ne
  have b : c = zero := funext (starts a.domain.1)
  subst c
  have z0 : Hill.bump v zero = v := by funext j;simp [Hill.bump,zero]
  exact ⟨plusWord v L, by simp [stack,joinV,List.append_assoc,plusWord,z0]⟩

#print axioms copyStack
end IHMS2.Arc
