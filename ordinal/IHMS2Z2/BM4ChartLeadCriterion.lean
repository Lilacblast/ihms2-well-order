import IHMS2Z2.BM4ChartLeadingTree
import IHMS2Z2.BM4ChartUpperBound

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

open OrdinalChart (Code IsWellOrder InitialIso Below)
open OrdinalTypes (Label OrdType typeOf)
variable {hM : Theory.Models M Z2}

open IHMS2.OrdinalComparison
open Z2BM4.CertifiedPresentation
open Columns Copies Forest
namespace Inner
variable {p q : CertifiedPresentation.Binary} {m : Nat}

theorem leadOrder (a : History.Presents p (History.Lead m)) : WeakOrder fullModel p := by
  constructor
  · exact fun i j k l h => (a.2 i k).mpr (matTrans ((a.2 _ _).mp l) ((a.2 _ _).mp h))
  intro i j k l
  rcases matTri (History.topTree (History.matrix m i)) (History.topTree (History.matrix m k))
    with e|e|e
  · exact .inl ((a.2 _ _).mpr e)
  · have t : History.Lead m i j := (a.2 i j).mp l
    unfold History.Lead at t
    rw [e] at t
    exact .inr ((a.2 _ _).mpr t)
  exact .inr ((a.2 _ _).mpr (matTrans e ((a.2 _ _).mp l)))

theorem leadBound (a : History.Presents p (History.Lead m)) :
    ChartBound p ↔ ProvenCover p := by
  rw [cover_iff_copy a.1,provenCopy_iff a.1]
  constructor
  · intro w M hM c
    apply (minimum_iff hM _).mpr
    intro H b
    obtain ⟨U,e⟩ := keepBranch a.1 hM H b
    have k := accurate c hM H
    exact noBranch ((leadOrder a).transfer a.1 k) (w M hM H k) U e
  intro w M hM X c
  exact numericWell ((minimum_iff (modelZ2 hM X) _).mp (w _ (modelZ2 hM X) c))

theorem onlyLead (a : Primitive.Graph History.characteristic q)
    (b : History.Presents p (History.Lead m)) :
    ChartBound (History.comparisonAt q m) ↔ ChartBound p := by
  rw [bound_iff a,←cover_iff_copy (History.comparisonPresents a m).1,leadBound b]
  exact History.comparison_iff_lead (History.comparisonPresents a m) b

theorem equality_of_leading (s : ∀ m, 2 ≤ m → ∃ p, History.Presents p (History.Lead m) ∧
    ∀ (M : Structure.{0,0,0,0} sig) (hM : Theory.Models M Z2) (X : Real M),
      Accurate (model hM X) → Nonempty (Leading hM X (relIn hM X p))) :
    ihms2Ordinal = z2Ordinal := by
  apply History.equality_of_heads
  intro n k
  obtain ⟨t,u,w⟩ := s n k
  refine ⟨t,u,(leadBound u).mp ?_⟩
  intro M hM X c
  obtain ⟨v⟩ := w M hM X c
  exact v.good

end Inner

#print axioms Inner.onlyLead
#print axioms Inner.equality_of_leading

end IHMS2.Internal.Chart
