import IHMS2Z2.BM4HistoryForest
import IHMS2Z2.BM4HistoryEquivalence
import IHMS2Z2.BM4InternalPeel

/-! The history cut depends exactly on the leading tree, even when the
    number of trees in a forest is nonstandard. -/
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

variable {m : Nat} {p h t l : Binary} {M : Structure.{0,0,0,0} sig}

theorem forestPeel (a : Presents p (fun i j => MatLT (matrix m i) (matrix m j)))
    (b : Presents h (Lead m)) (c : Presents t (Rest m)) (d : Presents l (Size m)) :
    Peel fullModel p h t l := by
  constructor
  · exact fun x => ⟨(matrix m x).length,(d.2 _ _).mpr rfl⟩
  · intro x y n rel sz
    obtain ⟨u,eu⟩ := onto (cutBound m x).2.2.1 (cutBound m x).2.2.2
    refine ⟨u,(matrix m u).length,(c.2 _ _).mpr eu.symm,(d.2 _ _).mpr rfl,
      (StandardCertificateTrace.below_iff ..).mpr ?_⟩
    have en : (matrix m x).length = n := (d.2 _ _).mp sz
    rw [eu,← en]
    exact cutDrop (certified m x).1 ((a.2 _ _).mp rel)
  · intro z y x lt hz
    apply (b.2 _ _).mpr
    have e := (b.2 _ _).mp hz
    unfold Lead at e ⊢
    rcases cutLex (certified m y).1 (certified m x).1 ((a.2 _ _).mp lt) with g|⟨g,_⟩
    · exact matTrans e g
    rwa [← g]
  · intro z x u tu hz
    apply (b.2 _ _).mpr
    have e := (b.2 _ _).mp hz
    have r : tailTrees (matrix m x) = matrix m u := (c.2 _ _).mp tu
    unfold Lead at e ⊢
    rw [← r] at e
    rcases (matTri _ _).resolve_left (cutSorted (certified m x).1) with g|g
    · rwa [g]
    exact matTrans e g
  · intro y x u ltx non tu
    have r : tailTrees (matrix m x) = matrix m u := (c.2 _ _).mp tu
    obtain ⟨v,ev⟩ := onto (cutBound m y).2.2.1 (cutBound m y).2.2.2
    refine ⟨v,(c.2 _ _).mpr ev.symm,(a.2 _ _).mpr ?_⟩
    rcases cutLex (certified m y).1 (certified m x).1 ((a.2 _ _).mp ltx) with g|⟨_,g⟩
    · exact False.elim (non ((b.2 _ _).mpr g))
    rw [ev,← r]
    exact g

theorem leadRefines (a : Presents p (fun i j => MatLT (matrix m i) (matrix m j)))
    (b : Presents h (Lead m)) : Refines h p := fun i j e =>
  (a.2 _ _).mpr (cutReflect (certified m i).1 (certified m j).1 ((b.2 i j).mp e))

theorem forestCut (a : Presents p (fun i j => MatLT (matrix m i) (matrix m j)))
    (b : Presents h (Lead m)) (hM : Theory.Models M Z2) (acc : Accurate M)
    (x : Num M) : Bad p x ↔ Bad h x := by
  obtain ⟨_,c⟩ := restPresents m
  obtain ⟨_,d⟩ := sizePresents m
  refine ⟨((forestPeel a b c d).transfer a.1 b.1 c.1 d.1 acc).bad hM,?_⟩
  rintro ⟨B,hx,v⟩
  refine ⟨B,hx,?_⟩
  intro y hy
  obtain ⟨z,hz,w⟩ := v y hy
  exact ⟨z,hz,acc.refines b.1 a.1 (leadRefines a b) _ _ w⟩

theorem comparison_iff_lead (a : Presents p (fun i j => MatLT (matrix m i) (matrix m j)))
    (b : Presents h (Lead m)) : ProvenCover p ↔ ProvenCover h := by
  obtain ⟨_,c⟩ := restPresents m
  obtain ⟨_,d⟩ := sizePresents m
  refine ⟨?_,(forestPeel a b c d).proven a.1 b.1 c.1 d.1⟩
  rintro ⟨q,hq,r,v⟩
  exact ⟨q,hq,fun i j g => r i j (leadRefines a b i j g),v⟩

theorem lead_iff_tree (b : Presents h (Lead m)) (g : Primitive.Graph bit p) :
    ProvenCover h ↔ SafeOnAccurate (growAt p m) := by
  obtain ⟨_,a⟩ := graphExists
  rw [← comparison_iff_lead (comparisonPresents a m) b,cover_iff_copy (comparisonPresents a m).1]
  exact concrete_equivalence a g m

theorem equality_of_heads (step : ∀ m, 2 ≤ m → ∃ h : Binary, Presents h (Lead m) ∧ ProvenCover h) :
    ihms2Ordinal = z2Ordinal := by
  apply equality_of_accurate
  intro m hm
  obtain ⟨h,b,d⟩ := step m hm
  obtain ⟨g,e⟩ := bitGraph
  exact ⟨g,e,(lead_iff_tree b e).mp d⟩

#print axioms forestPeel
#print axioms forestCut
#print axioms comparison_iff_lead
#print axioms equality_of_heads
end IHMS2.History
