import IHMS2Z2.BM4InternalArithmetic

/-! Exact criterion for the existence of an arithmetical presentation with
    a Z2 minimum proof.  Only models correct about *first-order* arithmetic
    need to be treated. -/
namespace IHMS2.Internal

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4 Z2BM4.CertifiedPresentation
open DiagramFormula (N S NT ST)
open DiagramColumns (Num Real column member columnAt zero succ)
variable {M : Structure.{0,0,0,0} sig}


open DiagramFormula (numberQuantifiers)
open Item1IntrinsicSevenChallenger (sentence)

def impliesEverywhere (p q : Binary) : Sentence sig :=
  let x : NT [N,N] [] := .bvar (.there .here)
  let y : NT [N,N] [] := .bvar .here
  .forallE N <| .forallE N <| .imp (at₂ p x y) (at₂ q x y)

theorem readEverywhere (p q : Binary) :
    (impliesEverywhere p q).TrueIn M ↔ ∀ x y : Num M, Rel p x y → Rel q x y := by
  simp only [impliesEverywhere,Formula.TrueIn,Formula.satisfies,at₂_read]
  rfl

theorem numericEverywhere {p q : Binary} (hp : numberQuantifiers p = true)
    (hq : numberQuantifiers q = true) : numberQuantifiers (impliesEverywhere p q) = true := by
  change (numberQuantifiers (at₂ p _ _) && numberQuantifiers (at₂ q _ _)) = true
  exact Bool.and_eq_true_iff.mpr ⟨(nq_subst _ _).trans hp,(nq_subst _ _).trans hq⟩

def Refines (p q : Binary) :=
  ∀ x y : Nat, Rel (M := fullModel) p x y → Rel (M := fullModel) q x y

theorem Accurate.refines (a : Accurate M) {p q : Binary}
    (hp : numberQuantifiers p = true) (hq : numberQuantifiers q = true)
    (f : Refines p q) (x y : Num M) : Rel p x y → Rel q x y :=
  (readEverywhere _ _).mp
    (a _ ⟨numericEverywhere hp hq,(readEverywhere _ _).mpr f⟩) x y

theorem Accurate.sameGraph (a : Accurate M) {p q : Binary} {f : Nat → Nat}
    (p' : Primitive.Graph f p) (q' : Primitive.Graph f q) (x y : Num M) :
    Rel p x y ↔ Rel q x y :=
  ⟨a.refines p'.1 q'.1 (fun i j h => (q'.2 i j).mpr ((p'.2 i j).mp h)) x y,
   a.refines q'.1 p'.1 (fun i j h => (p'.2 i j).mpr ((q'.2 i j).mp h)) x y⟩

def ProvenCover (p : Binary) : Prop :=
  ∃ q : Binary, numberQuantifiers q = true ∧ Refines p q ∧
    Nonempty (HilbertDerivation Z2 [] (sentence q))

def ProvenCopy (p : Binary) : Prop :=
  ∃ q : Binary, numberQuantifiers q = true ∧ Refines p q ∧ Refines q p ∧
    Nonempty (HilbertDerivation Z2 [] (sentence q))

theorem ProvenCover.min {p : Binary} (d : ProvenCover p)
    (hp : numberQuantifiers p = true) (hM : Theory.Models M Z2) (a : Accurate M) :
    (sentence p).TrueIn M := by
  obtain ⟨q,hq,f,⟨der⟩⟩ := d
  apply (minimum_iff hM p).mpr
  intro H h
  apply (minimum_iff hM q).mp (der.sound hM Env.empty) H
  exact ⟨h.1,fun i x y u v => a.refines hp hq f y x (h.2 i _ _ u v)⟩

theorem provenCopy_iff {p : Binary} (hp : numberQuantifiers p = true) :
    ProvenCopy p ↔ ∀ M : Structure.{0,0,0,0} sig,
      Theory.Models M Z2 → Accurate M → (sentence p).TrueIn M := by
  constructor
  · rintro ⟨q,hq,e,_,d⟩ M hM a
    exact ProvenCover.min ⟨q,hq,e,d⟩ hp hM a
  intro good
  obtain ⟨t,ht,d⟩ := guardedMinimum good
  exact ⟨guard t p,numeric_guard ht hp,fun x y l => (read_guard ..).mpr ⟨ht.2,l⟩,
    fun x y l => ((read_guard ..).mp l).2,History.entails_iff.mp d⟩

theorem cover_iff_copy {p : Binary} (hp : numberQuantifiers p = true) :
    ProvenCover p ↔ ProvenCopy p := by
  constructor
  · exact fun d => (provenCopy_iff hp).mpr (fun _ => d.min hp)
  rintro ⟨q,hq,e,_,d⟩
  exact ⟨q,hq,e,d⟩

theorem live_iff {g : Binary} (ok : Primitive.Graph History.bit g) (m : Nat) :
    ProvenCover (History.growAt g m) ↔ SafeOnAccurate (History.growAt g m) := by
  rw [cover_iff_copy (growNumeric ok m),provenCopy_iff (growNumeric ok m)]
  constructor
  · exact fun d M hM a _ => (minimum_iff hM _).mp (d M hM a)
  intro safe M hM a
  by_cases h : StandardNumbers M
  · exact standard_transfer hM h (History.grow_arith ok m) (History.grow_min ok m)
  exact (minimum_iff hM _).mpr (safe M hM a h)

#print axioms Accurate.sameGraph
#print axioms provenCopy_iff
#print axioms cover_iff_copy
#print axioms live_iff
end IHMS2.Internal
