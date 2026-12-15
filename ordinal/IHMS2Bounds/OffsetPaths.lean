import IHMS2Bounds.TwoRowCritical
namespace IHMS2.Arc
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem recordCut (f : Nat → Nat) (x : Nat) (L U : List Nat)
    (m : ∀ i ∈ U, x ≤ f i) (e : ∃ i ∈ U, f i = x) :
    records f (L ++ U) =
      (records f L).filter (fun y => decide (f y < x)) ++ records f U := by
  have h (y) : Above f y U ↔ y < x := by
    constructor
    · obtain ⟨i,l,rfl⟩ := e;exact fun a => a _ l
    exact fun b i w => Nat.lt_of_lt_of_le b (m _ w)
  induction L with
  | nil => simp [records]
  | cons i L ih =>
    rw [List.cons_append,records,ih,records]
    simp only [above_append,h]
    by_cases b : Above f (f i) L
    · by_cases c : f i < x <;> simp [b,c]
    simp [b]

structure Offset (M Y : Rows) (d p h : Nat) (v : Col) : Prop where
  mt : Mountain M (d+p)
  inside : 0 < p
  base : ∀ j, Y j 0 = 0
  pre : ∀ i, i < p → ∀ j, M j (d+i) = Y j i + v j
  edge : ∀ j, j ≤ h → M j (d+p) = Y j p + v j
  active : Active h (fun j => Y j p)
  active' : Active h (fun j => M j (d+p))

theorem Offset.cell (g : Offset M Y d p h v) (l : i ≤ p) (b : i < p ∨ j ≤ h) :
    M j (d+i) = Y j i + v j := by
  rcases Nat.lt_or_eq_of_le l with l|rfl
  · exact g.pre _ l _
  exact g.edge _ (by omega)

theorem Offset.origin (g : Offset M Y d p h v) (j) : M j d = v j := by
  simpa [g.base] using g.pre _ g.inside j

def Aligned (M Y : Rows) (d p h j : Nat) :=
  ∀ i, i ≤ p → i < p ∨ j ≤ h+1 →
    path M j (d+i) = past M j d ++ (path Y j i).map (d+·)

def Foot (Y : Rows) (p h j : Nat) :=
  ∀ i, i ≤ p → i < p ∨ j ≤ h+1 →
    ∃ u, u ∈ path Y j i ∧ ∀ k, j ≤ k → u < p ∨ k ≤ h → Y k u = 0

theorem Aligned.entry (e : Aligned M Y d p h j) (a : i ≤ p) (l : i < p ∨ j ≤ h+1) :
    d+r ∈ path M j (d+i) ↔ r ∈ path Y j i := by
  have t : d+r ∉ past M j d := fun m => Nat.not_le_of_gt (pastMem.mp m).2 (by omega)
  simp [e i a l,t]

theorem Aligned.parent (e : Aligned M Y d p h (j+1)) (a : i ≤ p) (l : i < p ∨ j ≤ h) :
    dad M j (d+i) = ((dad Y j i).map (d+·)).or (dad M j d) := by
  have z : (path Y (j+1) i).map (d+·) ≠ [] := by
    intro w
    have m := memLast Y (j+1) i
    rw [List.map_eq_nil_iff.mp w] at m;cases m
  rw [dad,e _ a (by omega),List.dropLast_append_of_ne_nil z,List.getLast?_append,
    ← List.map_dropLast,List.getLast?_map]
  rfl

theorem Offset.stepPath (g : Offset M Y d p h v)
    (e : Aligned M Y d p h j) (q : Foot Y p h j) : Aligned M Y d p h (j+1) := by
  intro i b l
  let D := (path Y j i).map (d+·)
  have z (x) (m : x ∈ path Y j i) : M j (d+x) = Y j x + v j :=
    g.cell (Nat.le_trans (pathLimit m) b) (by have := pathLimit m;omega)
  have t (x) (m : x ∈ D) : M j d ≤ M j x := by
    obtain ⟨y,k,rfl⟩ := List.mem_map.mp m
    rw [z _ k,g.origin];omega
  have r : ∃ x ∈ D, M j x = M j d := by
    obtain ⟨u,w,k⟩ := q _ b (by omega)
    refine ⟨_,List.mem_map.mpr ⟨_,w,rfl⟩,?_⟩
    rw [z _ w,k _ (Nat.le_refl _) (by have := pathLimit w;omega),g.origin,Nat.zero_add]
  rw [path,e _ b (by omega),recordCut _ _ _ _ t r,pastNext,path,← mapRecords]
  congr 2
  apply recordsOn
  intro x u y w
  simp [Function.comp_def,z x u,z y w]

#print axioms Offset.stepPath
end IHMS2.Arc
