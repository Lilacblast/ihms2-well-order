import IHMS2Z2.BM4ChartArithmeticTransfer
import IHMS2Z2.BM4InternalGuard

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

open DiagramFormula (numberQuantifiers)
open Z2BM4.CertifiedPresentation
open IHMS2.OrdinalComparison
open Item1IntrinsicSevenChallenger (sentence)
namespace Inner
variable {X : Real M} {p : CertifiedPresentation.Binary}

theorem accurate (a : Accurate M) (hM : Theory.Models M Z2) (X : Real M) :
    Accurate (model hM X) := fun φ d => ((Sync.empty hM X).arithmetic φ d.1).mpr (a φ d)

theorem numeral_eq (hM : Theory.Models M Z2) (X : Real M) (i : Nat) :
    FormalEndpoint.number (model hM X) i = FormalEndpoint.number M i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (succ (M := M)) ih

theorem standard_iff (hM : Theory.Models M Z2) (X : Real M) :
    StandardNumbers (model hM X) ↔ StandardNumbers M := by
  unfold StandardNumbers Function.Surjective
  exact forall_congr' (fun n : Num M => exists_congr fun i => by rw [numeral_eq])

theorem rel_iff (hM : Theory.Models M Z2) (X : Real M) (u : numberQuantifiers p = true)
    (x y : Num M) :
    CertifiedPresentation.Rel (M := model hM X) p x y ↔ CertifiedPresentation.Rel p x y :=
  (((Sync.empty hM X).push (s := N) (x := y) (y := y) rfl).push (s := N)
    (x := x) (y := x) rfl).arithmetic p u

theorem keepBranch (d : numberQuantifiers p = true) (hM : Theory.Models M Z2)
    (H : Real M) (a : Branch p H) :
    ∃ W : Real (model hM H), Branch p W := by
  obtain ⟨U,e⟩ := retained hM H
  have c (i x : Num M) : column (M := model hM H) U i x ↔ column H i x := e (pair i x)
  refine ⟨U,?_,?_⟩
  · intro i
    obtain ⟨x,t,g⟩ := a.1 i
    exact ⟨x,(c i x).mpr t,fun y r => g y ((c i y).mp r)⟩
  · intro i x y b s
    exact (rel_iff hM H d y x).mpr (a.2 _ _ _ ((c i x).mp b) ((c (succ i) y).mp s))

/-- Restrict the remaining problem to inner models with definable
    real selection, preservation of arithmetic and the rank supply. -/
def Safe (p : CertifiedPresentation.Binary) :=
  ∀ (M : Structure.{0,0,0,0} sig) (hM : Theory.Models M Z2) (X : Real M),
    Accurate (model hM X) → ¬StandardNumbers (model hM X) →
    ∀ U : Real (model hM X), ¬Branch p U

theorem safe_iff (d : numberQuantifiers p = true) : Safe p ↔ SafeOnAccurate p := by
  constructor
  · intro s M hM a k H b
    obtain ⟨U,l⟩ := keepBranch d hM H b
    exact s M hM H (accurate a hM H) (mt (standard_iff hM H).mp k) U l
  · intro s M hM X
    exact s _ (modelZ2 hM X)

theorem exact_criterion {g : CertifiedPresentation.Binary}
    (a : Primitive.Graph History.bit g) (m : Nat) :
    ProvenCover (History.growAt g m) ↔ Safe (History.growAt g m) :=
  (live_iff a m).trans (safe_iff (growNumeric a m)).symm

theorem equality (d : ∀ m, 2 ≤ m → ∃ g : CertifiedPresentation.Binary,
    Primitive.Graph History.bit g ∧ Safe (History.growAt g m)) :
    ihms2Ordinal = z2Ordinal := by
  apply equality_of_accurate
  intro m w
  obtain ⟨g,e,u⟩ := d m w
  exact ⟨g,e,(safe_iff (growNumeric e m)).mp u⟩

end Inner

#print axioms Inner.safe_iff
#print axioms Inner.exact_criterion
#print axioms Inner.equality

end IHMS2.Internal.Chart
