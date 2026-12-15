import IHMS2Bounds.OffsetPaths
namespace IHMS2.Arc
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem Offset.stepFoot (g : Offset M Y d p h v)
    (e : Aligned M Y d p h j) (q : Foot Y p h j)
    (w : Aligned M Y d p h (j+1)) : Foot Y p h (j+1) := by
  intro i a l
  obtain ⟨x,m,first⟩ := leastWitness (p:=fun x => x ∈ path Y (j+1) i) ⟨i,memLast _ _ _⟩
  have r := pathLimit m
  have x0 : dad Y j x = none := by
    cases z : dad Y j x with
    | none => rfl
    | some s =>
      have y := dadPath z
      exact False.elim (Nat.not_le_of_lt y.2 (first s (transit y.1 m)))
  obtain ⟨u,f,z⟩ := q x (by omega) (by omega)
  have t := pathLimit f
  have u0 := dadWhenZero (z j (Nat.le_refl _) (by omega))
  have pair : ChainPair M j (d+u) (d+x) := by
    refine ⟨(e.entry (by omega) (by omega)).mpr f,?_⟩
    rw [w.parent (by omega) (by omega),w.parent (by omega) (by omega),u0,x0]
  refine ⟨x,m,?_⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k prev =>
    intro lo hi
    have b := g.mt.law _ _ _ (by omega) pair k lo (by
      intro y l1 l2
      rw [g.cell (by omega) (by omega),g.cell (by omega) (by omega),
        z y (by omega) (by omega),prev y l2 (by omega) (by omega)])
    rw [g.cell (by omega) (by omega),g.cell (by omega) (by omega),z k (by omega) (by omega)] at b
    omega

theorem Offset.align (g : Offset M Y d p h v) (j) :
    Aligned M Y d p h j ∧ Foot Y p h j := by
  induction j with
  | zero =>
    refine ⟨?_,fun i _ _ => ⟨0,by simp [path],fun k _ _ => g.base k⟩⟩
    intro i _ _
    rw [path,past,path,path,show d+i+1 = d+(i+1) by omega,List.range_add]
    simp [List.range_succ]
  | succ j ih =>
    have a := g.stepPath ih.1 ih.2
    exact ⟨a,g.stepFoot ih.1 ih.2 a⟩

theorem Offset.joinPath (g : Offset M Y d p h v) (a : i ≤ p) (l : i < p ∨ j ≤ h+1) :
    d+r ∈ path M j (d+i) ↔ r ∈ path Y j i :=
  (g.align _).1.entry a l

theorem Offset.dads (g : Offset M Y d p h v) (a : i ≤ p) (l : i < p ∨ j ≤ h) (r) :
    dad M j (d+i) = some (d+r) ↔ dad Y j i = some r := by
  rw [(g.align _).1.parent a l]
  have m : dad M j d ≠ some (d+r) := fun e =>
    Nat.not_le_of_gt (dadPath e).2 (Nat.le_add_right _ _)
  cases y : dad Y j i <;> simp [Option.or,m]

theorem Offset.sameDad (g : Offset M Y d p h v) (a : i ≤ p) (l : i < p ∨ j ≤ h)
    (b : x ≤ p) (k : x < p ∨ j ≤ h) :
    dad M j (d+i) = dad M j (d+x) ↔ dad Y j i = dad Y j x := by
  cases y : dad Y j i with
  | none =>
    cases z : dad Y j x with
    | none => rw [(g.align _).1.parent a l,(g.align _).1.parent b k,y,z];simp
    | some r => rw [(g.dads b k _).mpr z,g.dads a l,y]
  | some r => rw [(g.dads a l _).mpr y,eq_comm,g.dads b k,eq_comm]

#print axioms Offset.sameDad
end IHMS2.Arc
