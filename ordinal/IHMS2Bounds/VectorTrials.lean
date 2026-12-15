import IHMS2Bounds.VectorMountain
namespace IHMS2.Hill
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem Bridge.alive (g : Bridge M Y d p h n) (w : r+i ≤ p) (l : j < h) :
    Live (drop M (d+r)) j i ↔ Live (drop Y r) j i := by
  have a := inDrop (Y:=Y) (j:=j) (Nat.le_add_right r i)
  have b := inDrop (Y:=M) (j:=j) (Nat.le_add_right (d+r) i)
  rw [Nat.add_sub_cancel_left] at a b
  rw [← a,← b,Nat.add_assoc,g.joinPath w (.inr (by omega))]

theorem Span.alive (g : Span M Y d p h n) (w : r+i ≤ p) (l : j < h) :
    Live (drop M (d+r)) j i ↔ Live (drop Y r) j i :=
  g.bridge.alive w l

theorem Bridge.amount (g : Bridge M Y d p h n) (w : r+i ≤ p) (j k) :
    (if j < h ∧ Live (drop M (d+r)) j i then k * delta (drop M (d+r)) (p-r) j else 0) =
    (if j < h ∧ Live (drop Y r) j i then k * delta (drop Y r) (p-r) j else 0) := by
  by_cases l : j < h
  · have q : delta (drop M (d+r)) (p-r) j = delta (drop Y r) (p-r) j := by
      simp only [delta,drop,Nat.add_zero,Nat.add_assoc d r,Nat.add_sub_of_le (by omega : r ≤ p),
        g.edge _ (Nat.le_of_lt l),g.cell (by omega : r ≤ p) (.inr (Nat.le_of_lt l)),
        Nat.add_sub_add_right]
    simp [l,g.alive w l,q]
  simp [l]

theorem Span.amount (g : Span M Y d p h n) (w : r+i ≤ p) (j k) :
    (if j < h ∧ Live (drop M (d+r)) j i then k * delta (drop M (d+r)) (p-r) j else 0) =
    (if j < h ∧ Live (drop Y r) j i then k * delta (drop Y r) (p-r) j else 0) :=
  g.bridge.amount w j k

theorem Bridge.chunkCell (g : Bridge M Y d p h n) (l : r+i ≤ p) (a : r+i < p ∨ j ≤ h) :
    chunk M (d+p) h (d+r) j i = chunk Y p h r j i + ones n j := by
  have z := g.amount l j 1
  simp only [Nat.one_mul] at z
  rw [chunk,chunk,rebase,rebase,Nat.add_sub_add_left,z,drop,drop,Nat.add_assoc,g.cell l a]
  omega

theorem Span.chunkCell (g : Span M Y d p h n) (l : r+i ≤ p) (a : r+i < p ∨ j ≤ h) :
    chunk M (d+p) h (d+r) j i = chunk Y p h r j i + ones n j :=
  g.bridge.chunkCell l a

theorem Bridge.loss (g : Bridge M Y d p h n) (sp : s < p) (l : r ≤ s) :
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

theorem Span.loss (g : Span M Y d p h n) (sp : s < p) (l : r ≤ s) :
    small M h (d+p) (d+s) (d+r) ↔ small Y h p s r :=
  g.bridge.loss sp l

theorem Bridge.parent (g : Bridge M Y d p h n) (e : dad Y h p = some s) :
    dad M h (d+p) = some (d+s) :=
  (g.dads (Nat.le_refl _) (.inr (Nat.le_refl _)) _).mpr e

theorem Span.parent (g : Span M Y d p h n) (e : dad Y h p = some s) :
    dad M h (d+p) = some (d+s) :=
  g.bridge.parent e

theorem Bridge.block (g : Bridge M Y d p h n)
    (e : dad Y h p = some s) (q : InR Y h p s r) (i j) :
    blockStream M h (d+p) (d+s) (d+r) j i =
    blockStream Y h p s r j i + ones n j := by
  have rp := (q.1.candidate (g.mountain.canon _) e).1
  have u := (g.candidates e _).mpr q
  have w := Nat.mod_lt i (Nat.sub_pos_of_lt rp)
  rw [blockStream,blockStream,actualColumn (g.mt.canon _) (g.parent e) u.1,
    actualColumn (g.mountain.canon _) e q.1,Nat.add_sub_add_left,
    g.amount (by omega),drop,drop,Nat.add_assoc,g.pre _ (by omega)]
  omega

theorem Span.block (g : Span M Y d p h n)
    (e : dad Y h p = some s) (q : InR Y h p s r) (i j) :
    blockStream M h (d+p) (d+s) (d+r) j i =
    blockStream Y h p s r j i + ones n j :=
  g.bridge.block e q i j

theorem Bridge.parts (g : Bridge M Y d p h n) :
    cols M 0 (d+p) = joinV (cols M 0 d) (ones n) (cols Y 0 p) := by
  rw [prefixData,joinV,mappedCols (M:=Y) (Y:=drop M d) (w:=p) (n:=n) (fun i w => g.pre _ w)]
  rfl

theorem Span.parts (g : Span M Y d p h n) :
    cols M 0 (d+p) = joinV (cols M 0 d) (ones n) (cols Y 0 p) :=
  g.bridge.parts

theorem Bridge.outputEq (g : Bridge M Y d p h n)
    (e : dad Y h p = some s) (q : InR Y h p s r) (k) :
    output M h (d+p) (d+s) (d+r) k =
      joinV (cols M 0 d) (ones n) (output Y h p s r k) := by
  rw [output,output,g.parts,Nat.add_sub_add_left,
    mappedCols (w:=k*(p-r)) (fun i _ => g.block e q i)]
  rw [joinV,joinV,plusJoin,List.append_assoc]
  rfl

theorem Span.outputEq (g : Span M Y d p h n)
    (e : dad Y h p = some s) (q : InR Y h p s r) (k) :
    output M h (d+p) (d+s) (d+r) k =
      joinV (cols M 0 d) (ones n) (output Y h p s r k) :=
  g.bridge.outputEq e q k

#print axioms Span.loss
#print axioms Span.outputEq
end IHMS2.Hill
