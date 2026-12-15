import IHMS2Bounds.SpireWords
namespace IHMS2.Spire
open Columns Copies Spine Certificate Routes Forest Crown
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

theorem liveBetween (m : r ∈ path M 1 p) (l : i < p-r) : Live (drop M r) 0 i := by
  have v := retainedAlong m (y:=r+i) (by simp [path];omega) (Nat.le_add_right _ _)
  simpa using (inDrop (Nat.le_add_right r i)).mp v

theorem streamRead (g : Mountain M p) (e : dad M 1 p = some s)
    (u : Tmp M 1 p s r) (j i) :
    blockStream M 1 p s r j i = M j (r + i%(p-r)) +
      (i/(p-r)+1) * inc (M 0 p - M 0 r) j := by
  have b := (u.candidate (g.canon _) e).1
  rw [blockStream,actualColumn (g.canon _) e u]
  cases j with
  | zero =>
    rw [if_pos ⟨Nat.zero_lt_one,liveBetween u.2 (Nat.mod_lt _ (by omega))⟩]
    simp [delta,drop,inc,Nat.add_sub_of_le (Nat.le_of_lt b)]
  | succ j => simp [drop,inc]

theorem towerOutput (g : Mountain M p) (e : dad M 1 p = some s)
    (u : Tmp M 1 p s r) (k) : output M 1 p s r k =
      cols M 0 r ++ tower (cols M r (p-r)) (M 0 p - M 0 r) (k+1) := by
  let t := M 0 p - M 0 r
  let B := blockStream M 1 p s r
  let V := cols M r (p-r)
  have b := (u.candidate (g.canon _) e).1
  have q : 0 < p-r := by omega
  have z : cols B 0 (p-r) = liftWord t V := by
    simp only [liftWord,V,cols,List.map_map]
    apply List.map_congr_left
    intro i d
    have l := List.mem_range.mp d
    funext j
    simp only [B,Nat.zero_add,streamRead g e u,Nat.mod_eq_of_lt l,Nat.div_eq_of_lt l,
      Nat.one_mul,Function.comp_apply,liftRow,t]
  have a (n) : cols B (0+(p-r)) n = liftWord t (cols B 0 n) := by
    simp only [liftWord,cols,List.map_map]
    apply List.map_congr_left
    intro i _
    funext j
    simp only [B,Nat.zero_add,streamRead g e u,Nat.add_mod_left,Nat.add_div_left _ q,
      Function.comp_apply,liftRow,t,Nat.succ_mul,Nat.add_assoc]
  have w : cols B 0 (k*(p-r)) = liftWord t (tower V t k) := by
    induction k with
    | zero => simp [tower,liftWord,cols]
    | succ k ih =>
      rw [Nat.succ_mul,Nat.add_comm,colsAdd,a,z,ih,tower,graft,liftJoin]
  have y : cols M 0 p = cols M 0 r ++ V := by
    unfold V
    simpa only [Nat.zero_add,Nat.add_sub_of_le (Nat.le_of_lt b)] using colsAdd M 0 r (p-r)
  rw [output,y,w,List.append_assoc,tower,graft]

#print axioms towerOutput
end IHMS2.Spire
