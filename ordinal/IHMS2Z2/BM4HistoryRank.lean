import IHMS2Z2.BM4HistoryFormula

/-! Transfer the minimum theorem on expansion histories to the whole ordinal.
    The full-model assertion follows from IHMS2 well-ordering. The derivation
    required for ranking quantifies over all models of the object theory. -/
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

variable {m : Nat} {g p : Binary}

theorem historyMinimum (m : Nat) (P : Nat → Prop) (inh : ∃ c, P c) :
    ∃ c, P c ∧ ∀ d, MatLT (matrix m d) (matrix m c) → ¬ P d := by
  let image := fun X => ∃ c, P c ∧ X = some (matrix m c)
  obtain ⟨x,hx⟩ := inh
  obtain ⟨_,⟨c,hc,rfl⟩,min⟩ := Public.leastStandard image
    (by rintro _ ⟨d,_,rfl⟩; exact (certified m d).1) ⟨_,x,hx,rfl⟩
  refine ⟨c,hc,fun d lt hd => ?_⟩
  rcases min _ ⟨d,hd,rfl⟩ with eq|l
  · rw [Option.some.inj eq] at lt
    exact matIrrefl lt
  · exact matAsym lt l

/-- This statement uses the ordinary natural numbers and *all* subsets. -/
theorem standardMinimum (ok : Primitive.Graph characteristic g) (m : Nat) :
    (sentence (comparisonAt g m)).TrueIn fullModel := by
  apply (Item1CounterexampleSource.satisfies_iff_minimumSentence _ _ fullModel).mp
  apply (Item1CounterexampleSource.satisfies_iff_minimal _ _ fullModel).mpr
  change ∀ P : Real fullModel, (∃ x, member x P) →
    ∃ x, member x P ∧ ∀ y, Rel (comparisonAt g m) y x → ¬ member y P
  intro P hp
  obtain ⟨c,pc,min⟩ := historyMinimum m (fun x => member (M := fullModel) x P) hp
  exact ⟨c,pc,fun d lt => min d ((readAt ok m d c).mp lt)⟩

def Covers (m : Nat) (φ : Binary) : Prop :=
  ∀ u v : Nat, MatLT (matrix m u) (matrix m v) → Rel (M := fullModel) φ u v

theorem covers (ok : Primitive.Graph characteristic g) (m : Nat) :
    Covers m (comparisonAt g m) := fun u v => (readAt ok m u v).mpr

/-- The derivation can concern any arithmetic relation containing the strict
    comparisons of histories. No functionality or trichotomy is needed. -/
theorem rank (arith : Arithmetic p) (d : HilbertDerivation Z2 [] (sentence p))
    (edges : Covers m p) :
    ∃ f : Nat → GeneratedArray,
      (∀ u, GeneratedStrictDescent (f u) (seedMatrix (proofCap arith d + 3))) ∧
      ∀ {v u}, MatLT (matrix m u) (matrix m v) → GeneratedStrictDescent (f u) (f v) := by
  let cmd := closedCommand arith d (R := fun u v => MatLT (matrix m u) (matrix m v)) edges
  exact Item1IntrinsicSourceRanking.rankClosed bm4WellOrdered
    Item1IntrinsicDescriptorHeap.fullSupply externalP (proofCap arith d) _ cmd.1 cmd.2

theorem layer (arith : Arithmetic p) (d : HilbertDerivation Z2 [] (sentence p))
    (edges : Covers m p) : ∃ f, Maps (Box Std m) (Bashicu.Term Bashicu.short) f := by
  classical
  obtain ⟨r,_,less⟩ := rank arith d edges
  let index (X : Columns.Matrix) := if h : Box Std m X then (onto h.1 h.2).choose else 0
  have rep (X : Columns.Matrix) (h : Box Std m X) : matrix m (index X) = X := by
    rw [show index X = _ from dif_pos h]
    exact (onto h.1 h.2).choose_spec
  refine ⟨fun X => code (r (index X)), fun X _ => fromBM4 (r (index X)).property, ?_⟩
  intro X Y x y l
  apply ltOfEarlier
  apply less
  rwa [rep X x,rep Y y]

def Entails (φ : Binary) : Prop :=
  ∀ M : Structure.{0,0,0,0} sig, Theory.Models M Z2 → (sentence φ).TrueIn M

theorem entails_iff : Entails p ↔ Nonempty (HilbertDerivation Z2 [] (sentence p)) := by
  constructor
  · exact fun h => ⟨NativeCompleteness.derive h⟩
  · rintro ⟨d⟩ M hM
    exact d.sound hM Env.empty

theorem equality_of_covers (h : ∀ m, ∃ p : Binary, Arithmetic p ∧ Covers m p ∧ Entails p) :
    ihms2Ordinal = z2Ordinal := by
  apply equality_of_layers
  intro m
  obtain ⟨p,a,e,d⟩ := h m
  exact layer a (NativeCompleteness.derive d) e

theorem equality_of_histories (h : ∀ m, ∃ g : Binary,
    Primitive.Graph characteristic g ∧ Entails (comparisonAt g m)) :
    ihms2Ordinal = z2Ordinal := by
  apply equality_of_covers
  intro m
  obtain ⟨g,ok,d⟩ := h m
  exact ⟨_,arithmeticAt ok m,covers ok m,d⟩

#print axioms standardMinimum
#print axioms rank
#print axioms layer
#print axioms entails_iff
#print axioms equality_of_histories
end IHMS2.History
