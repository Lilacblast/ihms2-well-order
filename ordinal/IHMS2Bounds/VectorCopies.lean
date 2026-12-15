import IHMS2Bounds.VectorSuffix
namespace IHMS2.Hill
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

structure Solid (M : Rows) (n d : Nat) : Prop where
  start : ∀ j, M j 0 = 0
  pos : ∀ i, 0 < i → i < d → ∀ j, j < n → 0 < M j i

theorem Solid.base (a : Solid M n d) (l : i < d) (j) (b : j ≤ n) :
    0 ∈ path M j i := by
  induction j with
  | zero => simp [path]
  | succ j ih =>
    obtain ⟨tail,eq⟩ := startZero (ih (by omega))
    apply liveOfHead eq
    intro x m
    have u := ordered M j i
    rw [eq] at u
    have w := pathLimit (R:=M) (j:=j) (i:=i) (v:=x) (by rw [eq];simp [m])
    rw [a.start]
    exact a.pos x ((List.pairwise_cons.mp u).1 _ m) (by omega) _ b

theorem Solid.read (a : Solid M n p) (g : Mountain M p)
    (e : dad M n p = some s) (t : Tmp M n p s 0) (v : Col)
    (b : ∀ j, v j = if j < n then M j p else 0) (j i) :
    blockStream M n p s 0 j i = M j (i%p) + (i/p+1)*v j := by
  have u := (t.candidate (g.canon _) e).1
  rw [blockStream,actualColumn (g.canon _) e t,Nat.sub_zero,b]
  by_cases l : j < n
  · have w : Live (drop M 0) j (i%p) := by
      simpa using (inDrop (Nat.zero_le (i%p))).mp (a.base (Nat.mod_lt _ u) (j+1) l)
    simp [l,w,delta,drop,a.start]
  simp [l,drop]

theorem Solid.copies (a : Solid M n p) (g : Mountain M p)
    (e : dad M n p = some s) (t : Tmp M n p s 0) (v : Col)
    (b : ∀ j, v j = if j < n then M j p else 0) (k) :
    output M n p s 0 k = blocks (cols M 0 p) v (k+1) := by
  let B := blockStream M n p s 0
  let V := cols M 0 p
  have q := (t.candidate (g.canon _) e).1
  have z : cols B 0 p = plusWord v V := by
    simp only [plusWord,V,cols,List.map_map]
    apply List.map_congr_left
    intro i d
    have l := List.mem_range.mp d
    funext j
    simp only [B,Nat.zero_add,a.read g e t v b,Nat.mod_eq_of_lt l,Nat.div_eq_of_lt l,
      Nat.one_mul,Function.comp_apply,bump]
  have w (m) : cols B (0+p) m = plusWord v (cols B 0 m) := by
    simp only [plusWord,cols,List.map_map]
    apply List.map_congr_left
    intro i _
    funext j
    simp only [B,Nat.zero_add,a.read g e t v b,Nat.add_mod_left,Nat.add_div_left _ q,
      Function.comp_apply,bump,Nat.succ_mul,Nat.add_assoc]
  have z' : cols B 0 (k*p) = plusWord v (blocks V v k) := by
    induction k with
    | zero => simp [blocks,plusWord,cols]
    | succ k ih =>
      rw [Nat.succ_mul,Nat.add_comm,colsAdd,w,z,ih,blocks,joinV,plusJoin]
  rw [output,Nat.sub_zero,z',blocks,joinV]

#print axioms Solid.copies
end IHMS2.Hill
