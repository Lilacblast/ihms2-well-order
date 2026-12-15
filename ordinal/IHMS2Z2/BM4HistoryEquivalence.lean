import IHMS2Z2.BM4HistoryBridge
import IHMS2Z2.BM4InternalSimulation

/-! Equivalence of the two proof obligations, at exactly the same row
    bound. Arbitrary (even partial) simulations are permitted. -/
namespace IHMS2.History

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4 Z2BM4.CertifiedPresentation
open DiagramFormula (N S NT numberQuantifiers)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open YesMetaZFC.BMS StabilityFrame
open Item1IntrinsicSevenChallenger (sentence externalP)
open Item1IntrinsicZ2Ranking (proofCap closedCommand)
open Item1Reduction.Oracle (seedMatrix)
open DiagramColumns (Num Real member)
open Columns Copies Forest BM4Bridge OrdinalComparison

open Internal

variable {m : Nat} {p q r : Binary}

theorem comparisonPresents (ok : Primitive.Graph characteristic p) (m : Nat) :
    Presents (comparisonAt p m) (fun i j => MatLT (matrix m i) (matrix m j)) := by
  refine ⟨?_,readAt ok m⟩
  have pure {B F} (a b : NT B F) : numberQuantifiers (at₂ p a b) = true :=
    (nq_subst _ _).trans ok.1
  change numberQuantifiers (at₂ p _ _) = true
  exact pure ..

theorem growPresents (ok : Primitive.Graph bit q) (m : Nat) :
    Presents (growAt q m) (edge m) := ⟨growNumeric ok m,grow_read ok m⟩

theorem byExpansion (a : Presents p (fun i j => MatLT (matrix m i) (matrix m j)))
    (b : Presents q (edge m))
    (c : Presents r (fun i j => ¬ MatLT (point m j) (matrix m i))) :
    Simulation fullModel p q r := by
  constructor
  · intro x z _
    refine ⟨0,(c.2 _ _).mpr ?_⟩
    change ¬MatLT (point m 0) (matrix m x)
    rw [point_root]
    exact matAsym ((Crown.rowSegment (certified m x).1 m).mp (certified m x).2.1)
  intro x y u h t
  have lt := (a.2 _ _).mp h
  have ge := (c.2 _ _).mp t
  have strict : MatLT (matrix m y) (point m u) := by
    rcases (matTri (point m u) (matrix m x)).resolve_left ge with e|g
    · rwa [e]
    exact matTrans lt g
  obtain ⟨v,ev,hv⟩ := hit m u ⟨matrix m y,(certified m y).1⟩ strict
  exact ⟨v,(b.2 _ _).mpr ev,(c.2 _ _).mpr hv⟩

theorem byComparison (a : Presents p (fun i j => MatLT (matrix m i) (matrix m j)))
    (b : Presents q (edge m))
    (c : Presents r (fun i j => ¬ MatLT (matrix m j) (point m i))) :
    Simulation fullModel q p r := by
  constructor
  · intro x z e
    obtain ⟨i,hi⟩ := inLayer ((b.2 _ _).mp e)
    exact ⟨i,(c.2 _ _).mpr (by change ¬MatLT (matrix m i) (point m x); rw [hi]; exact matIrrefl)⟩
  intro x y u h t
  have e := (b.2 _ _).mp h
  have lt : MatLT (point m y) (point m x) := edge_lt e
  have ge := (c.2 _ _).mp t
  obtain ⟨v,hv⟩ := inLayer e
  refine ⟨v,(a.2 _ _).mpr ?_,(c.2 _ _).mpr ?_⟩
  · change MatLT (matrix m v) (matrix m u)
    rw [hv]
    rcases (matTri (matrix m u) (point m x)).resolve_left ge with eq|g
    · rwa [eq]
    exact matTrans lt g
  change ¬ MatLT (matrix m v) (point m y)
  rw [hv]
  exact matIrrefl

theorem comparison_iff_tree (a : Presents p (fun i j => MatLT (matrix m i) (matrix m j)))
    (b : Presents q (edge m)) : ProvenCover p ↔ ProvenCover q := by
  obtain ⟨_,i⟩ := intoTree m
  obtain ⟨_,j⟩ := outOfTree m
  exact ⟨(byComparison a b j).proven b.1 a.1 j.1, (byExpansion a b i).proven a.1 b.1 i.1⟩

theorem concrete_equivalence (a : Primitive.Graph characteristic p) (b : Primitive.Graph bit q)
    (m : Nat) :
    ProvenCopy (comparisonAt p m) ↔ SafeOnAccurate (growAt q m) := by
  rw [← cover_iff_copy (comparisonPresents a m).1, ← Internal.live_iff b m]
  exact comparison_iff_tree (comparisonPresents a m) (growPresents b m)

#print axioms comparison_iff_tree
#print axioms concrete_equivalence
end IHMS2.History
