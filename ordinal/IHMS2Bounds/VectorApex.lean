import IHMS2Bounds.VectorCopies
namespace IHMS2.Hill
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

def summit (V : Matrix) (n : Nat) := V ++ [ones (n+1)]

structure Bank (V : Matrix) (n : Nat) : Prop where
  top : Std (summit V n)
  pos : 0 < V.length
  depth : 0 < n
  fill : Filled n V

@[simp] theorem summitLen (V n) : (summit V n).length = V.length+1 := by simp [summit]

theorem atSummit (V n j) : rows (summit V n) j V.length = ones (n+1) j := by
  exact postRows V [ones (n+1)] j 0

theorem summitActive (V n) : Active n (fun j => rows (summit V n) j V.length) := by
  constructor
  · simp [atSummit,ones]
  intro j u
  simp [atSummit,ones,Nat.not_lt_of_ge u]

theorem summitLimit (V n) : Public.LimitAt (some (summit V n)) :=
  ⟨_,summitLen _ _,n,(summitActive V n).1⟩

theorem Bank.solid (a : Bank V n) : Solid (rows (summit V n)) n V.length :=
  ⟨starts a.top.domain.1,fun i b l j w => by rw [summit,preRows l];exact a.fill i b l j w⟩

theorem Bank.tree (a : Bank V n) : Tree (summit V n) := by
  refine ⟨a.top,by simp [summit],?_⟩
  intro i b l
  rw [summitLen] at l
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with t|t
  · exact a.solid.pos i b t 0 a.depth
  subst i;simp [atSummit,ones]

theorem Bank.fs (a : Bank V n) (k) :
    Public.FS (some (summit V n)) k (some (blocks V (ones n) (k+1))) := by
  let M := rows (summit V n)
  have q := a.top.domain.1 V.length (by simp)
  have z : M n V.length = 1 := by simp [M,atSummit,ones]
  have e : dad M n V.length = some 0 := by
    have m := q.canon n V.length (Nat.le_refl _)
    change M n _ = (dad M n _).elim _ _ at m
    cases d : dad M n V.length with
    | none => simp [d,z] at m
    | some s =>
      rcases Nat.eq_zero_or_pos s with r|r
      · rw [r]
      have l := (dadPath d).2
      have u := insideRank (priorRows (dadPath d).1 (by omega : 1 ≤ n+1)) (memLast M 0 _) l
      have y : M 0 V.length = 1 := by simp [M,atSummit,ones]
      exact False.elim (Nat.not_le_of_lt u (y.symm ▸ a.solid.pos s r l 0 a.depth))
  obtain ⟨r,f⟩ := pickExists (q.canon n) (summitActive V n).1
  obtain rfl := Nat.eq_zero_of_le_zero ((pickIn e f).1.bound (q.canon n) e)
  have v := a.solid.copies q e (ordinaryRoot e).1 (ones n) (by
    intro j
    rw [atSummit]
    unfold ones
    by_cases l : j < n
    · simp [l,show j < n+1 by omega]
    simp [l]) k
  rw [show cols (rows (summit V n)) 0 V.length = V from rowsPre V _] at v
  rw [← v]
  exact .expand (summitLen _ _) (.copy n 0 0 (summitActive V n) e f)

theorem Bank.rise (g : Bank V n) (a : Std A) (l : MatLT A (summit V n)) :
    MatLT A (joinV V (ones n) A) := by
  have q : MatLT A (blocks V (ones n) (A.length+1)) :=
    (g.fs A.length).beyond a l g.top.domain.1 (stdBounded g.top) (summitLimit V n) (Nat.le_refl _)
  exact (blocksBelow (matAsym q)).resolve_right (fun v => (List.length_pos_iff.mp g.pos) v.2)

theorem Bank.filled (g : Bank V n) (A) : Filled n (joinV V (ones n) A) := by
  intro i b l j u
  rcases Nat.lt_or_ge i V.length with w|w
  · rw [joinV,preRows w];exact g.fill _ b w _ u
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le w
  simp only [joinV,List.length_append,plusSize] at l
  rw [joinV,postRows,plusRead _ _ (by omega)]
  simp [ones,u]

theorem Bank.single (g : Bank V n) (A) : Single (joinV V (ones n) A) :=
  fun i b w => g.filled _ i b w _ g.depth

#print axioms Bank.fs
#print axioms Bank.rise
end IHMS2.Hill
