import IHMS2Bounds.SingleTrees
namespace IHMS2.Forest
open Columns Copies Spine Certificate Routes
variable {M N : Rows} {A B C D E L R S T U V X Y Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

def power (A : Matrix) (k : Nat) : Matrix := (List.replicate k A).flatten

@[simp] theorem powerZero (A) : power A 0 = [] := rfl

@[simp] theorem powerSucc (A k) : power A (k+1) = A ++ power A k := by
  simp only [power,List.replicate_succ,List.flatten_cons]

@[simp] theorem powerLen (A k) : (power A k).length = k*A.length := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem wholeBlock (g : Mountain M p) (e : dad M 0 p = some 0) (k) :
    output M 0 p 0 0 k = power (cols M 0 p) (k+1) := by
  let B := blockStream M 0 p 0 0
  have c (j x) : B j x = M j (x%p) := by
    unfold B blockStream
    rw [actualColumn (g.canon _) e (ordinaryRoot e).1]
    simp [drop]
  have shift (w) : cols B (0+p) w = cols B 0 w := by
    have t : drop B p = B := by
      funext j x
      simp only [drop,c,Nat.add_mod_left]
    conv => rhs;rw [← t]
    simp [cols,drop]
  have a : SameUntil B M p := fun x v j => (c j x).trans (by rw [Nat.mod_eq_of_lt v])
  rw [output,Nat.sub_zero,powerSucc]
  suffices h : cols B 0 (k*p) = power (cols M 0 p) k by rw [← h]
  induction k with
  | zero => simp [cols]
  | succ k ih =>
    rw [Nat.succ_mul,Nat.add_comm,colsAdd,shift,equalLen a,ih,powerSucc]

theorem blockPositive (g : Mountain M p) (e : dad M h p = some s)
    (f : IsPicked M h p r) (pos : ∀ i, 0 < i → i ≤ p → 0 < M 0 i)
    (ex : h ≠ 0 ∨ s ≠ 0) (i) : 0 < blockStream M h p s r 0 i := by
  have u := (pickIn e f).1
  have rp := (u.candidate (g.canon _) e).1
  rw [blockStream,actualColumn (g.canon _) e u]
  let x := i % (p-r)
  have l : x < p-r := Nat.mod_lt _ (Nat.sub_pos_of_lt rp)
  rcases Nat.eq_zero_or_pos (r+x) with z|z
  · have rz : r = 0 := by omega
    have xz : i%(p-r) = 0 := by change x = 0;omega
    have hl : 0 < h := by
      apply Nat.pos_of_ne_zero
      intro v;subst h
      have eq := zeroPick (g.canon _) e f
      have := ex.resolve_left (by simp)
      omega
    rw [xz,if_pos ⟨hl,liveZero _ _⟩]
    have p0 := pos p (by omega) (Nat.le_refl _)
    rw [delta,drop,drop,Nat.add_zero,Nat.add_sub_of_le (Nat.le_of_lt rp)]
    by_cases t : M 0 r = 0
    · rw [t,Nat.zero_add,Nat.sub_zero];exact Nat.mul_pos (Nat.succ_pos _) p0
    exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero t) (Nat.le_add_right _ _)
  exact Nat.lt_of_lt_of_le (pos _ z (by omega)) (Nat.le_add_right _ _)

theorem copySingle (g : Mountain M p) (e : dad M h p = some s)
    (f : IsPicked M h p r) (pos : ∀ i, 0 < i → i ≤ p → 0 < M 0 i)
    (ex : h ≠ 0 ∨ s ≠ 0) (k) : Single (output M h p s r k) := by
  intro i a b
  simp only [output,List.length_append,colsSize] at b
  rw [output]
  rcases Nat.lt_or_ge i p with v|v
  · rw [preRows (by simpa using v),colsRead M v];exact pos _ a (by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le v
  have t := postRows (cols M 0 p) (cols (blockStream M h p s r) 0 (k*(p-r))) 0 j
  rw [colsSize,colsRead _ (by omega)] at t
  rw [t];exact blockPositive g e f pos ex _

#print axioms wholeBlock
#print axioms blockPositive
#print axioms copySingle
end IHMS2.Forest
