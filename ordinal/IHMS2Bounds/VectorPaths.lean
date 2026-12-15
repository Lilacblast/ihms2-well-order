import IHMS2Bounds.VectorApex
namespace IHMS2.Hill
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

structure Span (M Y : Rows) (d p h n : Nat) : Prop where
  mt : Mountain M (d+p)
  solid : Solid M n d
  pos : 0 < d
  depth : 0 < n
  inside : 0 < p
  base : ∀ j, Y j 0 = 0
  pre : ∀ i, i < p → ∀ j, M j (d+i) = Y j i + ones n j
  edge : ∀ j, j ≤ h → M j (d+p) = Y j p + ones n j
  active : Active h (fun j => Y j p)
  active' : Active h (fun j => M j (d+p))

structure Bridge (M Y : Rows) (d p h n : Nat) : Prop where
  mt : Mountain M (d+p)
  solid : Solid M 1 d
  pos : 0 < d
  depth : 0 < n
  inside : 0 < p
  base : ∀ j, Y j 0 = 0
  pre : ∀ i, i < p → ∀ j, M j (d+i) = Y j i + ones n j
  edge : ∀ j, j ≤ h → M j (d+p) = Y j p + ones n j
  active : Active h (fun j => Y j p)
  active' : Active h (fun j => M j (d+p))

theorem Span.bridge (g : Span M Y d p h n) : Bridge M Y d p h n :=
  ⟨g.mt,⟨g.solid.start,fun i b l j u => g.solid.pos i b l j (by have := g.depth;omega)⟩,
    g.pos,g.depth,g.inside,g.base,g.pre,g.edge,g.active,g.active'⟩

theorem Bridge.cell (g : Bridge M Y d p h n) (l : i ≤ p) (b : i < p ∨ j ≤ h) :
    M j (d+i) = Y j i + ones n j := by
  rcases Nat.lt_or_eq_of_le l with l|rfl
  · exact g.pre _ l _
  exact g.edge _ (by omega)

theorem Span.cell (g : Span M Y d p h n) (l : i ≤ p) (b : i < p ∨ j ≤ h) :
    M j (d+i) = Y j i + ones n j :=
  g.bridge.cell l b

theorem Bridge.paths (g : Bridge M Y d p h n) (a : i ≤ p) (l : i < p ∨ j ≤ h+1) :
    ∃ pre : List Nat, (∀ y ∈ pre, y < d) ∧
      path M j (d+i) = pre ++ (path Y j i).map (d+·) := by
  have v : path (drop M d) j i = path Y j i := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [path,ih (by omega),path]
      apply recordsOn
      intro x s y t
      have u := pathLimit s
      have w := pathLimit t
      simp only [drop,g.cell (show x ≤ p by omega) (by omega : x < p ∨ j ≤ h),
        g.cell (show y ≤ p by omega) (by omega : y < p ∨ j ≤ h),Nat.add_lt_add_iff_right]
  have e := pathDrop M d j i
  rwa [v] at e

theorem Span.paths (g : Span M Y d p h n) (a : i ≤ p) (l : i < p ∨ j ≤ h+1) :
    ∃ pre : List Nat, (∀ y ∈ pre, y < d) ∧
      path M j (d+i) = pre ++ (path Y j i).map (d+·) :=
  g.bridge.paths a l

theorem Bridge.joinPath (g : Bridge M Y d p h n) (a : i ≤ p) (l : i < p ∨ j ≤ h+1) :
    d+r ∈ path M j (d+i) ↔ r ∈ path Y j i := by
  obtain ⟨xs,a,e⟩ := g.paths a l
  have w : d+r ∉ xs := fun m => Nat.not_lt_of_ge (Nat.le_add_right _ _) (a _ m)
  rw [e,List.mem_append,or_iff_right w];simp

theorem Span.joinPath (g : Span M Y d p h n) (a : i ≤ p) (l : i < p ∨ j ≤ h+1) :
    d+r ∈ path M j (d+i) ↔ r ∈ path Y j i :=
  g.bridge.joinPath a l

theorem Bridge.dads (g : Bridge M Y d p h n) (a : i ≤ p) (l : i < p ∨ j ≤ h) (r) :
    dad M j (d+i) = some (d+r) ↔ dad Y j i = some r := by
  obtain ⟨xs,b,e⟩ := g.paths a (by omega : i < p ∨ j+1 ≤ h+1)
  have ne : (path Y (j+1) i).map (d+·) ≠ [] := by
    intro z
    have t := memLast Y (j+1) i
    rw [List.map_eq_nil_iff.mp z] at t;cases t
  rw [dad,e,List.dropLast_append_of_ne_nil ne,List.getLast?_append,
    ← List.map_dropLast,List.getLast?_map,dad]
  cases y : (path Y (j+1) i).dropLast.getLast? with
  | some y => simp [Option.or]
  | none =>
    have z : xs.getLast? ≠ some (d+r) :=
      fun q => Nat.not_lt_of_ge (Nat.le_add_right _ _) (b _ (List.mem_of_getLast? q))
    simp [Option.or,z]

theorem Span.dads (g : Span M Y d p h n) (a : i ≤ p) (l : i < p ∨ j ≤ h) (r) :
    dad M j (d+i) = some (d+r) ↔ dad Y j i = some r :=
  g.bridge.dads a l r

theorem Bridge.early (g : Bridge M Y d p h n) (l : r < d)
    (m : r ∈ path M 1 (d+i)) : r = 0 := by
  have u := insideRank m (s:=d) (by simp [path];omega) l
  have b : M 0 d = 1 := by simpa [g.base,ones,g.depth] using g.pre 0 g.inside 0
  exact Nat.eq_zero_of_not_pos (fun q => by have := g.solid.pos _ q l 0 Nat.zero_lt_one;omega)

theorem Span.early (g : Span M Y d p h n) (l : r < d)
    (m : r ∈ path M 1 (d+i)) : r = 0 :=
  g.bridge.early l m

theorem Bridge.lowDad (g : Bridge M Y d p h n) (a : i ≤ p) (l : i < p ∨ j ≤ h)
    (b : j < n) (y : dad Y j i = none) :
    Y j i = 0 ∧ dad M j (d+i) = some 0 := by
  have e := g.mt.canon j (d+i) (by omega)
  rw [g.cell a l,ones,if_pos b] at e
  cases t : dad M j (d+i) with
  | none => simp [t] at e
  | some r =>
    have rd : r < d := by
      apply Nat.lt_of_not_ge;intro u
      obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le u
      rw [(g.dads a l _).mp t] at y;contradiction
    obtain rfl := g.early rd (priorRows (dadPath t).1 (by omega))
    simp [t,g.solid.start] at e
    exact ⟨e,rfl⟩

theorem Span.lowDad (g : Span M Y d p h n) (a : i ≤ p) (l : i < p ∨ j ≤ h)
    (b : j < n) (y : dad Y j i = none) :
    Y j i = 0 ∧ dad M j (d+i) = some 0 :=
  g.bridge.lowDad a l b y

#print axioms Span.lowDad
end IHMS2.Hill
