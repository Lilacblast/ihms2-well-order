import IHMS2Z2.BM4ChartNumericOrder
import IHMS2Z2.BM4ChartBranchTransfer
import IHMS2Z2.BM4HistoryCritical
import IHMS2Z2.BM4HistoryEquivalence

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
namespace Inner
variable {X : Real M} {p : CertifiedPresentation.Binary}

theorem noBranch (tr : WeakOrder (model hM X) p)
    (d : Well (CodeLe (hM := hM) (X := X) (relIn hM X p)) Codes) :
    ∀ U : Real (model hM X), ¬ Branch p U := by
  intro U b
  let R : Obj hM X := U
  have e : ∀ i, ∃ n, R.has (pair i n) ∧ ∀ k, R.has (pair i k) → k = n := b.1
  have s := codeSequence e
  apply d R (fun i => (s i).1)
  exact codeDescent (relInDef hM X p) tr.trans
    (fun i => b.2 i _ _ (s i).2 (s (succ i)).2)

theorem numericWell (d : ∀ U : Real (model hM X), ¬ Branch p U) :
    Well (CodeLe (hM := hM) (X := X) (relIn hM X p)) Codes := by
  intro R w b
  have u (i x : Num M) : R.has (pair i x) ↔ x = get R i := by
    rw [← row_has]
    exact (show (row R i).has x ↔ x = get R i from
      Iff.trans (iff_of_eq (congrArg (fun t : Obj hM X => t.has x) (w i))) (has_token ..))
  refine d R ⟨?_,?_⟩
  · intro i
    change Num M at i
    change ∃! x : Num M, R.has (pair i x)
    exact ⟨get R i,(u i _).mpr rfl,fun x e => (u i x).mp e⟩
  intro i x y a c
  change Num M at i x y
  rw [(u i x).mp a, (u (succ i) y).mp c]
  exact Classical.byContradiction (b i (succ i) (self_succ hM i))

def ChartBound (p : CertifiedPresentation.Binary) :=
  ∀ (M : Structure.{0,0,0,0} sig) (hM : Theory.Models M Z2) (X : Real M),
    Accurate (model hM X) → Well (CodeLe (hM := hM) (X := X) (relIn hM X p)) Codes

theorem bound_iff (a : Primitive.Graph History.characteristic p) (m : Nat) :
    ChartBound (History.comparisonAt p m) ↔ ProvenCopy (History.comparisonAt p m) := by
  have u := History.comparisonPresents a m
  rw [provenCopy_iff u.1]
  constructor
  · intro w M hM c
    apply (minimum_iff hM _).mpr
    intro H b
    obtain ⟨U,e⟩ := keepBranch u.1 hM H b
    have k := accurate c hM H
    exact noBranch ((History.comparisonOrder u).transfer u.1 k) (w M hM H k) U e
  intro w M hM X c
  exact numericWell ((minimum_iff (modelZ2 hM X) _).mp (w _ (modelZ2 hM X) c))

theorem chartEquality (a : Primitive.Graph History.characteristic p)
    (w : ∀ m, 2 ≤ m → ChartBound (History.comparisonAt p m)) :
    ihms2Ordinal = z2Ordinal := by
  obtain ⟨g,u⟩ := History.bitGraph
  apply equality
  intro m k
  exact ⟨g,u,(safe_iff (growNumeric u m)).mpr
    ((History.concrete_equivalence a u m).mp ((bound_iff a m).mp (w m k)))⟩

theorem towerEquality (a : Primitive.Graph History.characteristic p)
    (w : ∀ m, 2 ≤ m → ∀ (M : Structure.{0,0,0,0} sig) (hM : Theory.Models M Z2)
      (X : Real M), Accurate (model hM X) →
      Nonempty (Tower (CodeLe (hM := hM) (X := X)
        (relIn hM X (History.comparisonAt p m))) Codes)) :
    ihms2Ordinal = z2Ordinal := by
  apply chartEquality a
  intro m k M hM X c
  obtain ⟨t⟩ := w m k M hM X c
  exact t.forest

end Inner

#print axioms Inner.bound_iff
#print axioms Inner.towerEquality

end IHMS2.Internal.Chart
