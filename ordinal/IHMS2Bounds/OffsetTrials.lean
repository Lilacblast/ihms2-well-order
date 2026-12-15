import IHMS2Bounds.OffsetMountain
namespace IHMS2.Arc
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem offsetCols (a : ∀ i, i < w → ∀ j, Y j i = M j i + v j) :
    cols Y 0 w = plusWord v (cols M 0 w) := by
  simp only [cols,plusWord,List.map_map,Nat.zero_add]
  apply List.map_congr_left
  intro i m
  exact funext (a i (List.mem_range.mp m))

theorem Offset.alive (g : Offset M Y d p h v) (w : r+i ≤ p) (l : j < h) :
    Live (drop M (d+r)) j i ↔ Live (drop Y r) j i := by
  have a := inDrop (Y:=Y) (j:=j) (Nat.le_add_right r i)
  have b := inDrop (Y:=M) (j:=j) (Nat.le_add_right (d+r) i)
  rw [Nat.add_sub_cancel_left] at a b
  rw [← a,← b,Nat.add_assoc,g.joinPath w (.inr (by omega))]

theorem Offset.amount (g : Offset M Y d p h v) (w : r+i ≤ p) (j k) :
    (if j < h ∧ Live (drop M (d+r)) j i then k * delta (drop M (d+r)) (p-r) j else 0) =
    (if j < h ∧ Live (drop Y r) j i then k * delta (drop Y r) (p-r) j else 0) := by
  by_cases l : j < h
  · have q : delta (drop M (d+r)) (p-r) j = delta (drop Y r) (p-r) j := by
      simp only [delta,drop,Nat.add_zero,Nat.add_assoc d r,Nat.add_sub_of_le (by omega : r ≤ p),
        g.edge _ (Nat.le_of_lt l),g.cell (by omega : r ≤ p) (.inr (Nat.le_of_lt l)),
        Nat.add_sub_add_right]
    simp [l,g.alive w l,q]
  simp [l]

theorem Offset.chunkCell (g : Offset M Y d p h v) (l : r+i ≤ p) (a : r+i < p ∨ j ≤ h) :
    chunk M (d+p) h (d+r) j i = chunk Y p h r j i + v j := by
  have z := g.amount l j 1
  simp only [Nat.one_mul] at z
  rw [chunk,chunk,rebase,rebase,Nat.add_sub_add_left,z,drop,drop,Nat.add_assoc,g.cell l a]
  omega

theorem Offset.loss (g : Offset M Y d p h v) (sp : s < p) (l : r ≤ s) :
    small M h (d+p) (d+s) (d+r) ↔ small Y h p s r := by
  simp only [small,trial,samePre]
  have t := chunkLast g.active' (Nat.add_le_add_left (Nat.le_of_lt sp) d)
  rw [Nat.add_sub_add_left] at t
  change MatLT (cols (chunk M (d+p) h (d+r)) 0 (d+p-(d+r)+1))
    (cols (chunk M (d+p) h (d+s)) 0 (d+p-(d+s)+1)) ↔
    MatLT (cols (chunk Y p h r) 0 (p-r+1)) (cols (chunk Y p h s) 0 (p-s+1))
  rw [Nat.add_sub_add_left,Nat.add_sub_add_left]
  apply lossEq (by omega) t (chunkLast g.active (Nat.le_of_lt sp))
  intro i u j v
  rw [g.chunkCell (by omega) (by omega),g.chunkCell (by omega) (by omega)]
  simp

theorem Offset.parent (g : Offset M Y d p h v) (e : dad Y h p = some s) :
    dad M h (d+p) = some (d+s) :=
  (g.dads (Nat.le_refl _) (.inr (Nat.le_refl _)) _).mpr e

theorem Offset.block (g : Offset M Y d p h v)
    (e : dad Y h p = some s) (q : InR Y h p s r) (i j) :
    blockStream M h (d+p) (d+s) (d+r) j i =
    blockStream Y h p s r j i + v j := by
  have rp := (q.1.candidate (g.mountain.canon _) e).1
  have u := (g.candidates e _).mpr q
  have w := Nat.mod_lt i (Nat.sub_pos_of_lt rp)
  rw [blockStream,blockStream,actualColumn (g.mt.canon _) (g.parent e) u.1,
    actualColumn (g.mountain.canon _) e q.1,Nat.add_sub_add_left,
    g.amount (by omega),drop,drop,Nat.add_assoc,g.pre _ (by omega)]
  omega

theorem Offset.parts (g : Offset M Y d p h v) :
    cols M 0 (d+p) = joinV (cols M 0 d) v (cols Y 0 p) := by
  rw [prefixData,joinV,offsetCols (M:=Y) (Y:=drop M d) (w:=p) (v:=v) (fun i w => g.pre _ w)]

theorem Offset.outputEq (g : Offset M Y d p h v)
    (e : dad Y h p = some s) (q : InR Y h p s r) (k) :
    output M h (d+p) (d+s) (d+r) k =
      joinV (cols M 0 d) v (output Y h p s r k) := by
  rw [output,output,g.parts,Nat.add_sub_add_left,
    offsetCols (w:=k*(p-r)) (fun i _ => g.block e q i)]
  rw [joinV,joinV,plusJoin,List.append_assoc]

#print axioms Offset.loss
#print axioms Offset.outputEq
end IHMS2.Arc
