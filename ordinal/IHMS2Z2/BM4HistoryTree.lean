import IHMS2Z2.BM4HistoryCode
import IHMS2Z2.BM4OrdinalSegments
import Mathlib.SetTheory.Ordinal.Rank

/-! One bit per finite path suffices.  The support of the tree is defined by
    actually running the history starting at the row apex. -/
namespace IHMS2.History

open Columns Copies Engine Routes Crown Primrec
open Forest (Std)

variable {A B : Columns.Matrix} {m k : Nat}

open BM4Bridge OrdinalComparison Certificate
open OrdinalComparison (earlier)

def choices (c : Nat) : List Nat := (Denumerable.ofNat (List Nat) c).reverse

def child (x i : Nat) : Nat := (Nat.pair i x).succ

theorem choices_zero : choices 0 = [] := by simp [choices]

theorem choices_child (x i : Nat) : choices (child x i) = choices x ++ [i] := by
  simp [choices, child, Denumerable.ofNat_nat]

theorem choicesPR : Primrec choices := by
  have h : Primrec (fun c : Nat => (Encodable.decode c : Option (List Nat)).getD []) :=
    option_getD.comp Primrec.decode (const [])
  exact (list_reverse.comp h).of_eq (fun i => by rw [Denumerable.decode_eq_ofNat]; rfl)

def initial (m : Nat) := pack (m+1) (start m)

theorem seedValid (m : Nat) : Valid (m+1) (start m) := by
  refine ⟨(seedAt m).property.domain.1,?_⟩
  change Below (m+1) [Columns.zero,ones (m+1)]
  intro c h j l
  rcases List.mem_cons.mp h with rfl|h
  · rfl
  obtain rfl := List.mem_singleton.mp h
  exact if_neg (Nat.not_lt_of_ge l)

theorem initialPR : Primrec initial := by
  have z : Primrec (fun m => pad (m+1) Columns.zero) :=
    list_map (g := fun _ _ => 0) (list_range.comp Primrec.succ) (const 0)
  have o : Primrec (fun m => pad (m+1) (ones (m+1))) :=
    list_map (g := fun m => ones (m+1)) (list_range.comp Primrec.succ)
      (Primrec.ite (nat_lt.comp snd (Primrec.succ.comp fst)) (const 1) (const 0))
  exact list_cons.comp z (list_cons.comp o (const []))

def trace (m x : Nat) := follow (m+1) (initial m) (choices x)
def point (m x : Nat) := Engine.read (trace m x)
def live (m x : Nat) : Bool := decide (0 < (trace m x).length)

theorem tracePR : Primrec₂ trace :=
  followPR (Primrec.succ.comp fst) (initialPR.comp fst) (choicesPR.comp snd)

theorem livePR : Primrec₂ live :=
  (nat_lt.comp (const 0) (list_length.comp (tracePR.comp fst snd))).decide

theorem trace_valid (m x : Nat) :
    Std (point m x) ∧ Valid (m+1) (point m x) ∧ trace m x = pack (m+1) (point m x) := by
  obtain ⟨B,b,s,v⟩ := run_valid (seedValid m) (seedAt m).property (choices x)
  change trace m x = pack (m+1) B at b
  unfold point
  rw [b,packId v.bound]
  exact ⟨s,v,rfl⟩

theorem point_root (m : Nat) : point m 0 = start m := by
  unfold point trace
  rw [choices_zero]
  exact packId (seedValid m).bound

theorem point_child (m x i : Nat) :
    Public.FS (some (point m x)) i (some (point m (child x i))) := by
  obtain ⟨_,v,b⟩ := trace_valid m x
  obtain ⟨Y,u,h,g⟩ := step v i
  have eq : trace m (child x i) = advance (m+1) (trace m x) i := by
    simp [trace, choices_child, follow]
  rw [b,h] at eq
  rwa [show point m (child x i) = Y by unfold point; rw [eq,packId g.bound]]

theorem live_iff (m x : Nat) : live m x = true ↔ point m x ≠ [] := by
  simp [live,(trace_valid m x).2.2,pack,List.length_pos_iff]

def edge (m y x : Nat) : Prop := live m x = true ∧ ∃ i, y = child x i

def node (m x : Nat) : FiniteTerm := ⟨point m x,(trace_valid m x).1⟩

theorem edge_lt {y x : Nat} (h : edge m y x) : earlier (node m y) (node m x) := by
  obtain ⟨a,i,rfl⟩ := h
  exact Move.strict ⟨(live_iff m x).mp a,i,point_child m x i⟩ (trace_valid m x).2.1.mountain

instance edge_wf (m : Nat) : IsWellFounded Nat (edge m) :=
  ⟨Subrelation.wf (fun {_ _} e => edge_lt e) (InvImage.wf (node m) finiteWO.wf)⟩

#print axioms livePR
#print axioms edge_wf

/-- Every strict predecessor lies at or below one of the immediate children.
    This uses actual fundamental-sequence cofinality, including successors. -/
theorem hit (m x : Nat) (b : FiniteTerm) (h : earlier b (node m x)) :
    ∃ y, edge m y x ∧ ¬ earlier (node m y) b := by
  change MatLT b.val (point m x) at h
  have ne : point m x ≠ [] := by
    intro e
    rw [e] at h
    generalize b.val = B at h
    cases h
  obtain ⟨i,C,u,above⟩ := Certificate.cofinal (trace_valid m x).1 b.property h
  have e := (point_child m x i).unique u
  subst C
  exact ⟨child x i, ⟨(live_iff _ _).mpr ne,i,rfl⟩,above⟩

noncomputable abbrev treeRank (m : Nat) := IsWellFounded.rank (edge m)

theorem treeRank_eq (m x : Nat) :
    treeRank m x = Ordinal.typein earlier (node m x) := by
  induction x using (edge_wf m).wf.induction with
  | h x ih =>
    apply le_antisymm
    · rw [treeRank, IsWellFounded.rank_eq]
      apply Ordinal.iSup_le
      intro y
      exact Order.succ_le_of_lt (lt_of_eq_of_lt (ih _ y.property)
        ((Ordinal.typein_lt_typein earlier).mpr (edge_lt y.property)))
    rw [← IsWellFounded.rank_eq_typein, IsWellFounded.rank_eq]
    apply Ordinal.iSup_le
    intro b
    obtain ⟨y,e,large⟩ := hit _ _ b.val b.property
    rw [IsWellFounded.rank_eq_typein]
    apply Order.succ_le_of_lt
    refine lt_of_le_of_lt ?_ (IsWellFounded.rank_lt_of_rel e)
    rw [show IsWellFounded.rank _ _ = _ from ih y e]
    exact le_of_not_gt (fun h => large ((Ordinal.typein_lt_typein _).mp h))

theorem rootRank (m : Nat) : treeRank m 0 = rowOrdinal m := by
  rw [treeRank_eq,row_eq,show node m 0 = seedAt m from Subtype.ext (point_root m)]

#print axioms treeRank_eq
#print axioms rootRank
end IHMS2.History
