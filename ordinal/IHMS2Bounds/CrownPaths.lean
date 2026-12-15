import IHMS2Bounds.EpsilonFixed
namespace IHMS2.Crown
open Columns Copies Spine Certificate Routes Forest
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

def shift (n : Nat) (c : Col) : Col := fun j => c j + ones n j

def wrap (n : Nat) (L : Matrix) := zero :: L.map (shift n)

theorem wrapUp (t : MatLT L R) (n : Nat) : MatLT (wrap n L) (wrap n R) := by
  apply MatLT.rest
  induction t with
  | shorter => exact .shorter
  | first g =>
    obtain ⟨j,u,w⟩ := g
    exact .first ⟨j,fun i a => congrArg (· + ones n i) (u i a),Nat.add_lt_add_right w _⟩
  | rest _ ih => exact .rest ih

theorem wrapSign (n : Nat) (L R) : MatLT (wrap n L) (wrap n R) ↔ MatLT L R := by
  refine ⟨fun l => ?_,fun t => wrapUp t _⟩
  rcases matTri L R with t|t|t
  · exact t
  · subst L;exact False.elim (matIrrefl l)
  exact False.elim (matAsym l (wrapUp t n))

theorem wrapBound (a : Below n L) : Below n (wrap n L) := by
  intro c v j l
  rcases List.mem_cons.mp v with rfl|q
  · rfl
  obtain ⟨x,t,rfl⟩ := List.mem_map.mp q
  simp [shift,ones,Nat.not_lt_of_ge l,a x t j l]

theorem readWrap (n j : Nat) (l : i < A.length) :
    rows (wrap n A) j (i+1) = rows A j i + ones n j := by
  simp [wrap,rows,List.getElem?_eq_getElem l,shift]

theorem wrapSingle (pos : 0 < n) (A) : Single (wrap n A) := by
  rintro (_|i) h l
  · omega
  simp [wrap] at l
  rw [readWrap _ _ l];simp [ones,pos]

/-- Earlier columns are fully translated. Only the active part of the last one is used. -/
structure Fits (M Y : Rows) (p h n : Nat) : Prop where
  pos : h < n
  root : ∀ j, Y j 0 = 0
  pre : ∀ i, i < p → ∀ j, Y j (i+1) = M j i + ones n j
  edge : ∀ j, j ≤ h → Y j (p+1) = M j p + ones n j

theorem Fits.cell (f : Fits M Y p h n) (a : i ≤ p) (l : j ≤ h) :
    Y j (i+1) = M j i + 1 := by
  have w : Y j (i+1) = M j i + ones n j := by
    rcases Nat.lt_or_eq_of_le a with v|v
    · exact f.pre _ v _
    subst i;exact f.edge _ l
  rw [w,ones,if_pos (Nat.lt_of_le_of_lt l f.pos)]

theorem Fits.paths (f : Fits M Y p h n) (a : i ≤ p) (l : j ≤ h+1) :
    path Y j (i+1) = 0 :: (path M j i).map Nat.succ := by
  induction j with
  | zero => simp only [path,List.range_succ_eq_map (n:=i+1)]
  | succ j ih =>
    have small (x) (m : x ∈ path M j i) :=
      f.cell (Nat.le_trans (pathLimit m) a) (by omega : j ≤ h)
    have t : Above (Y j) (Y j 0) ((path M j i).map Nat.succ) := by
      intro u v
      obtain ⟨x,q,rfl⟩ := List.mem_map.mp v
      rw [f.root,small x q];omega
    rw [path,ih (by omega),records,if_pos t,path,← mapRecords]
    congr 2
    apply recordsOn
    intro x m y q
    simp only [small x m,small y q,Nat.add_lt_add_iff_right]

def fresh : Option Nat → Nat
  | none => 0
  | some i => i+1

theorem freshInj {a b} : fresh a = fresh b ↔ a = b := by
  cases a <;> cases b <;> simp [fresh]

theorem Fits.dads (f : Fits M Y p h n) (a : i ≤ p) (l : j ≤ h) :
    dad Y j (i+1) = some (fresh (dad M j i)) := by
  have e : (path M (j+1) i).map Nat.succ ≠ [] :=
    fun t => by have := List.map_eq_nil_iff.mp t;have z := memLast M (j+1) i;rw [this] at z;cases z
  rw [dad,f.paths a (by omega),List.dropLast_cons_of_ne_nil e,
    List.getLast?_cons,← List.map_dropLast,List.getLast?_map,dad]
  cases (path M (j+1) i).dropLast.getLast? <;> rfl

#print axioms wrapSign
#print axioms wrapBound
#print axioms Fits.paths
#print axioms Fits.dads
end IHMS2.Crown
