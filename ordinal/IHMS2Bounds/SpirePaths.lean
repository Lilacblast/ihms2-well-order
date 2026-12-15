import IHMS2Bounds.SpireApex
namespace IHMS2.Spire
open Columns Copies Spine Certificate Routes Forest Crown
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

def bump (d : Nat) (Y : Rows) : Rows := fun j i => Y j i + inc d j

theorem bumpPath (d Y j i) : path (bump d Y) j i = path Y j i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [path,ih,path]
    apply recordsOn
    simp [bump]

structure Band (M Y : Rows) (d p : Nat) : Prop where
  mt : Mountain M (d+p)
  pos : 0 < d
  fst : ∀ i, i < d → M 0 i = i
  mid : ∀ i, 0 < i → i < d → 0 < M 1 i
  eq : drop M d = bump d Y
  base : ∀ j, Y j 0 = 0

structure Region (M Y : Rows) (d p t : Nat) : Prop where
  mt : Mountain M (d+p)
  depth : 0 < t
  fst : M 0 0 = 0
  mid : ∀ i, 0 < i → i < d → M 0 i < t → 0 < M 1 i
  eq : drop M d = bump t Y
  base : ∀ j, Y j 0 = 0

structure Zone (M Y : Rows) (d p t : Nat) : Prop where
  mt : Mountain M (d+p)
  depth : 0 < t
  fst : M 0 0 = 0
  mid : ∀ i, 0 < i → i < d → M 0 i < t → Visible M d i → 0 < M 1 i
  eq : drop M d = bump t Y
  base : ∀ j, Y j 0 = 0

theorem Region.zone (g : Region M Y d p t) : Zone M Y d p t :=
  ⟨g.mt,g.depth,g.fst,fun i l u e _ => g.mid i l u e,g.eq,g.base⟩

theorem Band.region (g : Band M Y d p) : Region M Y d p d :=
  ⟨g.mt,g.pos,g.fst 0 g.pos,fun i l u _ => g.mid i l u,g.eq,g.base⟩

theorem Zone.cell (g : Zone M Y d p t) (j i) : M j (d+i) = Y j i + inc t j := by
  change drop M d j i = _
  rw [g.eq];rfl

theorem Region.cell (g : Region M Y d p t) (j i) : M j (d+i) = Y j i + inc t j :=
  g.zone.cell j i

theorem Zone.low (g : Zone M Y d p t) (i) : M 0 (d+i) = Y 0 i + t :=
  g.cell 0 i

theorem Region.low (g : Region M Y d p t) (i) : M 0 (d+i) = Y 0 i + t :=
  g.zone.low i

theorem Zone.high (g : Zone M Y d p t) (u : 0 < j) (i) : M j (d+i) = Y j i := by
  rw [g.cell,inc,if_neg (Nat.ne_of_gt u),Nat.add_zero]

theorem Region.high (g : Region M Y d p t) (u : 0 < j) (i) : M j (d+i) = Y j i :=
  g.zone.high u i

theorem Zone.paths (g : Zone M Y d p t) (j i) :
    ∃ pre : List Nat, (∀ y ∈ pre, y < d) ∧
      path M j (d+i) = pre ++ (path Y j i).map (d+·) := by
  have e := pathDrop M d j i
  rwa [g.eq,bumpPath] at e

theorem Region.paths (g : Region M Y d p t) (j i) :
    ∃ pre : List Nat, (∀ y ∈ pre, y < d) ∧
      path M j (d+i) = pre ++ (path Y j i).map (d+·) :=
  g.zone.paths j i

theorem Zone.joinPath (g : Zone M Y d p t) :
    d+r ∈ path M j (d+i) ↔ r ∈ path Y j i := by
  obtain ⟨xs,a,e⟩ := g.paths j i
  have n : d+r ∉ xs := fun m => Nat.not_lt_of_ge (Nat.le_add_right _ _) (a _ m)
  rw [e,List.mem_append,or_iff_right n];simp

theorem Region.joinPath (g : Region M Y d p t) :
    d+r ∈ path M j (d+i) ↔ r ∈ path Y j i :=
  g.zone.joinPath

theorem Zone.dads (g : Zone M Y d p t) (j i r) :
    dad M j (d+i) = some (d+r) ↔ dad Y j i = some r := by
  obtain ⟨xs,a,e⟩ := g.paths (j+1) i
  have ne : (path Y (j+1) i).map (d+·) ≠ [] := by
    intro z
    have t := memLast Y (j+1) i
    rw [List.map_eq_nil_iff.mp z] at t;cases t
  rw [dad,e,List.dropLast_append_of_ne_nil ne,List.getLast?_append,
    ← List.map_dropLast,List.getLast?_map,dad]
  cases h : (path Y (j+1) i).dropLast.getLast? with
  | some y => simp [Option.or]
  | none =>
    have z : xs.getLast? ≠ some (d+r) :=
      fun q => Nat.not_lt_of_ge (Nat.le_add_right _ _) (a _ (List.mem_of_getLast? q))
    simp [Option.or,z]

theorem Region.dads (g : Region M Y d p t) (j i r) :
    dad M j (d+i) = some (d+r) ↔ dad Y j i = some r :=
  g.zone.dads j i r

theorem Zone.dadNone (g : Zone M Y d p t) (l : i ≤ p) (a : dad Y 0 i = none) :
    Y 0 i = 0 ∧ dad M 0 (d+i) = dad M 0 d := by
  have eq := g.mt.canon 0 (d+i) (by omega)
  have u := g.depth
  have v : M 0 d = t := by simpa [g.base] using g.low 0
  rw [g.low] at eq
  cases e : dad M 0 (d+i) with
  | none => simp [e] at eq;omega
  | some r =>
    have rd : r < d := by
      apply Nat.lt_of_not_ge;intro x
      obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le x
      rw [(g.dads _ _ _).mp e] at a;contradiction
    have path0 : d ∈ path M 0 (d+i) := by simp [path];omega
    have z := insideRank (dadPath e).1 path0 rd
    simp [e] at eq
    refine ⟨by omega,?_⟩
    exact (immediate (pastMem.mpr ⟨retainedAlong (dadPath e).1 path0 (Nat.le_of_lt rd),rd⟩)
      (by omega)).symm

theorem Region.dadNone (g : Region M Y d p t) (l : i ≤ p) (a : dad Y 0 i = none) :
    Y 0 i = 0 ∧ dad M 0 (d+i) = dad M 0 d :=
  g.zone.dadNone l a

theorem Zone.ordinary (g : Zone M Y d p t) : Canonical Y 0 p := by
  intro i l
  cases e : dad Y 0 i with
  | none => exact (g.dadNone l e).1
  | some r =>
    have t := g.mt.canon 0 (d+i) (by omega)
    rw [g.low,(g.dads _ _ _).mpr e] at t
    simp only [Option.elim,g.low] at t
    change Y 0 i = Y 0 r + 1
    omega

theorem Region.ordinary (g : Region M Y d p t) : Canonical Y 0 p :=
  g.zone.ordinary

theorem Zone.clear (g : Zone M Y d p t) (l : i ≤ p) (u : Y 0 i = 0) (j) : Y j i = 0 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rcases Nat.eq_zero_or_pos j with rfl|q
    · exact u
    have f : ChainPair M 0 (d+0) (d+i) :=
      ⟨by simp [path];omega,(g.dadNone (Nat.zero_le _) (dadWhenZero (g.base 0))).2.trans
        (g.dadNone l (dadWhenZero u)).2.symm⟩
    have z := g.mt.law _ _ _ (by omega) f j q (by
      intro k v w
      rw [g.high v,g.high v,g.base,ih k w])
    rw [g.high q,g.high q,g.base] at z
    exact Nat.eq_zero_of_le_zero z

theorem Region.clear (g : Region M Y d p t) (l : i ≤ p) (u : Y 0 i = 0) (j) : Y j i = 0 :=
  g.zone.clear l u j

theorem Band.cell (g : Band M Y d p) (j i) : M j (d+i) = Y j i + inc d j :=
  g.region.cell j i

theorem Band.low (g : Band M Y d p) (i) : M 0 (d+i) = Y 0 i + d :=
  g.region.low i

theorem Band.high (g : Band M Y d p) (u : 0 < j) (i) : M j (d+i) = Y j i :=
  g.region.high u i

theorem Band.paths (g : Band M Y d p) (j i) :
    ∃ pre : List Nat, (∀ y ∈ pre, y < d) ∧
      path M j (d+i) = pre ++ (path Y j i).map (d+·) :=
  g.region.paths j i

theorem Band.joinPath (g : Band M Y d p) :
    d+r ∈ path M j (d+i) ↔ r ∈ path Y j i :=
  g.region.joinPath

theorem Band.dads (g : Band M Y d p) (j i r) :
    dad M j (d+i) = some (d+r) ↔ dad Y j i = some r :=
  g.region.dads j i r

theorem Band.ordinary (g : Band M Y d p) : Canonical Y 0 p :=
  g.region.ordinary

theorem Band.clear (g : Band M Y d p) (l : i ≤ p) (u : Y 0 i = 0) (j) : Y j i = 0 :=
  g.region.clear l u j

theorem Band.dadNone (g : Band M Y d p) (l : i ≤ p) (a : dad Y 0 i = none) :
    Y 0 i = 0 ∧ dad M 0 (d+i) = some (d-1) := by
  have t := g.mt.canon 0 (d+i) (by omega)
  have u := g.pos
  rw [g.low] at t
  cases e : dad M 0 (d+i) with
  | none => simp [e] at t;omega
  | some r =>
    have v : r < d := by
      apply Nat.lt_of_not_ge;intro x
      obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le x
      rw [(g.dads _ _ _).mp e] at a;contradiction
    simp [e,g.fst _ v] at t
    exact ⟨by omega,by congr 1;omega⟩

#print axioms Band.ordinary
#print axioms Band.clear
end IHMS2.Spire
