import IHMS2Bounds.TreeSuccessor
namespace IHMS2.Forest
open Columns Copies Spine Certificate Routes
variable {M N : Rows} {A B C D E L R S T U V X Y Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

theorem toRight (z : M 0 b = 0) (pos : 0 < h) (v : r ∈ path M h (b+p)) : b ≤ r := by
  apply Nat.le_of_not_gt;intro l
  have t : b ∈ path M 0 (b+p) := by simp [path];omega
  have a := insideRank (priorRows v (by omega : 0+1 ≤ h)) t l
  omega

theorem boundaryPath (z : M 0 b = 0) (pos : 0 < h) (p) :
    path M h (b+p) = (path (drop M b) h p).map (b+·) := by
  obtain ⟨xs,t,e⟩ := pathDrop M b h p
  have n : xs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x u
    exact Nat.not_le_of_gt (t x u) (toRight z pos (p:=p) (by rw [e];simp [u]))
  rwa [n,List.nil_append] at e

theorem boundaryDad (z : M 0 b = 0) (h p) :
    dad M h (b+p) = (dad (drop M b) h p).map (b+·) := by
  rw [dad,boundaryPath z (Nat.succ_pos _),← List.map_dropLast,List.getLast?_map,dad]

theorem boundaryRoot (z : M 0 b = 0) (pos : 0 < h) (p s r) :
    InR M h (b+p) (b+s) (b+r) ↔ InR (drop M b) h p s r := by
  have e : dad M h (b+r) = dad M h (b+s) ↔ dad (drop M b) h r = dad (drop M b) h s := by
    rw [boundaryDad z,boundaryDad z]
    cases dad (drop M b) h r <;> cases dad (drop M b) h s <;> simp
  rw [InR,InR,Tmp,Tmp,e,boundaryPath z pos]
  simp [TailEq,drop]

theorem prefixData (M : Rows) (b p) :
    cols M 0 (b+p) = cols M 0 b ++ cols (drop M b) 0 p := by
  rw [colsAdd];simp [cols,drop]

theorem dropMore (M : Rows) (b p) : drop (drop M b) p = drop M (b+p) := by
  funext j x;simp [drop,Nat.add_assoc]

theorem prefixTrial (M : Rows) (b h p r) :
    trial M h (b+p) (b+r) = cols M 0 b ++ trial (drop M b) h p r := by
  rw [trial,prefixData,trial,Nat.add_sub_add_left,dropMore,List.append_assoc]

theorem smallPrefix (M : Rows) (b h p s r) :
    small M h (b+p) (b+s) (b+r) ↔ small (drop M b) h p s r := by
  rw [small,prefixTrial,prefixTrial,samePre,small]

#print axioms boundaryPath
#print axioms boundaryDad
#print axioms boundaryRoot
#print axioms smallPrefix
end IHMS2.Forest
