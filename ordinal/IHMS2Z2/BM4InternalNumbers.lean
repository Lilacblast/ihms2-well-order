import IHMS2Z2.BM4InternalBranch

/-! Arithmetic absoluteness for models with standard number sort.
    No fullness assumption is made on their set sort. -/
namespace IHMS2.Internal

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4 Z2BM4.CertifiedPresentation
open DiagramFormula (N S NT ST)
open DiagramColumns (Num Real column member columnAt zero succ)
variable {M : Structure.{0,0,0,0} sig}

open FormalEndpoint (number)
open DiagramPairing (add)
open Item1IntrinsicArithmeticLeaves (Arithmetic)

def StandardNumbers (M : Structure.{0,0,0,0} sig) := Function.Surjective (number M)

theorem numeral_inj (hM : Theory.Models M Z2) : Function.Injective (number M) := by
  have nz : ∀ i : Num M, succ i ≠ zero M := hM _ .nonzero
  have inj : ∀ i j : Num M, succ i = succ j → i = j := hM _ .injective
  intro i
  induction i with
  | zero =>
    rintro (_|j) eq
    · rfl
    · exact (nz _ eq.symm).elim
  | succ i ih =>
    rintro (_|j) eq
    · exact (nz _ eq).elim
    · exact congrArg Nat.succ (ih (inj _ _ eq))

def mul (a b : Num M) : Num M := M.funcInterp .mul (.cons a (.cons b .nil))

theorem number_add (hM : Theory.Models M Z2) (i j : Nat) :
    add (number M i) (number M j) = number M (i+j) := by
  have az : ∀ a : Num M, add a (zero M) = a := hM _ .addZero
  have asu : ∀ a b : Num M, add a (succ b) = succ (add a b) := hM _ .addSucc
  induction j with
  | zero => exact az _
  | succ j ih => exact (asu _ _).trans (congrArg succ ih)

theorem number_mul (hM : Theory.Models M Z2) (i j : Nat) :
    mul (number M i) (number M j) = number M (i*j) := by
  have mz : ∀ a : Num M, mul a (zero M) = zero M := hM _ .mulZero
  have ms : ∀ a b : Num M, mul a (succ b) = add (mul a b) a := hM _ .mulSucc
  induction j with
  | zero => exact mz _
  | succ j ih =>
    rw [Nat.mul_succ,number,ms,ih,number_add hM]

variable {B F : SortContext sig}

structure MatchEnv (e : Env fullModel B F) (v : Env M B F) : Prop where
  bound : ∀ x : Variable B N, v.boundVal x = number M (e.boundVal x)
  free : ∀ x : Variable F N, v.freeVal x = number M (e.freeVal x)

theorem MatchEnv.push {e : Env fullModel B F} {v : Env M B F} (a : MatchEnv e v) (i : Nat) :
    MatchEnv (e.pushBound (sort := N) i) (v.pushBound (number M i)) :=
  ⟨by intro x; cases x with | here => rfl | there x => exact a.bound x, a.free⟩

private def Agree (M : Structure.{0,0,0,0} sig) :
    (s : sig.SortSymbol) → M.Carrier s → fullModel.Carrier s → Prop
  | .num, x, y => x = number M y
  | .set, _, _ => True

private theorem termAny (hM : Theory.Models M Z2) {e : Env fullModel B F} {v : Env M B F}
    (a : MatchEnv e v) {s} (t : Term sig B F s) : Agree M s (t.eval v) (t.eval e) := by
  match s, t with
  | .set, _ => trivial
  | .num, .bvar x => exact a.bound x
  | .num, .fvar x => exact a.free x
  | .num, .app Func.zero .nil => rfl
  | .num, .app Func.succ (.cons x .nil) => exact congrArg succ (termAny hM a x)
  | .num, .app Func.add (.cons x (.cons y .nil)) =>
    exact (congrArg₂ add (termAny hM a x) (termAny hM a y)).trans (number_add hM _ _)
  | .num, .app Func.mul (.cons x (.cons y .nil)) =>
    exact (congrArg₂ mul (termAny hM a x) (termAny hM a y)).trans (number_mul hM _ _)
termination_by structural t

theorem term (hM : Theory.Models M Z2) {e : Env fullModel B F} {v : Env M B F}
    (a : MatchEnv e v) (t : NT B F) : t.eval v = number M (t.eval e) :=
  termAny hM a t

theorem absolute (hM : Theory.Models M Z2) (std : StandardNumbers M)
    {φ : Formula sig B F} (ok : Arithmetic φ)
    {e : Env fullModel B F} {v : Env M B F} (a : MatchEnv e v) :
    φ.satisfies v ↔ φ.satisfies e := by
  induction φ with
  | truth | falsum => rfl
  | rel => exact False.elim ok
  | @equal _ _ s x y =>
    change s = N at ok
    subst s
    simp only [Formula.satisfies,term hM a,(numeral_inj hM).eq_iff]
  | neg _ ih => exact not_congr (ih ok a)
  | imp _ _ il ir => exact imp_congr (il ok.1 a) (ir ok.2 a)
  | conj _ _ il ir => exact and_congr (il ok.1 a) (ir ok.2 a)
  | disj _ _ il ir => exact or_congr (il ok.1 a) (ir ok.2 a)
  | iff _ _ il ir => exact iff_congr (il ok.1 a) (ir ok.2 a)
  | forallE s _ ih =>
    have en : s = N := ok.1
    subst s
    simp only [Formula.satisfies]
    refine ⟨fun h i => (ih ok.2 (a.push i)).mp (h _), ?_⟩
    intro h x
    obtain ⟨i,rfl⟩ := std x
    exact (ih ok.2 (a.push i)).mpr (h _)
  | existsE s _ ih =>
    have en : s = N := ok.1
    subst s
    simp only [Formula.satisfies]
    refine ⟨?_,fun ⟨i,h⟩ => ⟨_,(ih ok.2 (a.push i)).mpr h⟩⟩
    rintro ⟨x,h⟩
    obtain ⟨i,rfl⟩ := std x
    exact ⟨_,(ih ok.2 (a.push i)).mp h⟩

theorem rel_absolute (hM : Theory.Models M Z2) (std : StandardNumbers M)
    {p : Binary} (ok : Arithmetic p) (x y : Nat) :
    Rel p (number M x) (number M y) ↔ Rel (M := fullModel) p x y := by
  apply absolute hM std ok
  constructor
  · intro t; cases t
  intro t
  cases t with | here => rfl | there t => cases t with | here => rfl | there t => cases t

#print axioms rel_absolute

open Item1IntrinsicSevenChallenger (sentence)

theorem standard_transfer (hM : Theory.Models M Z2) (std : StandardNumbers M)
    {p : Binary} (arith : Arithmetic p) (min : (sentence p).TrueIn fullModel) :
    (sentence p).TrueIn M := by
  have truth := (Item1CounterexampleSource.satisfies_iff_minimal language.toMembership p fullModel).mp
    ((Item1CounterexampleSource.satisfies_iff_minimumSentence language.toMembership p fullModel).mpr min)
  apply (Item1CounterexampleSource.satisfies_iff_minimumSentence _ _ M).mp
  apply (Item1CounterexampleSource.satisfies_iff_minimal _ _ M).mpr
  change ∀ P : Real M, (∃ x, member x P) →
    ∃ x, member x P ∧ ∀ y, Rel p y x → ¬member y P
  rintro P ⟨a,ha⟩
  obtain ⟨n,rfl⟩ := std a
  let Q : Real fullModel := fun i : Nat => member (number M i) P
  obtain ⟨x,hx,least⟩ := truth Q ⟨n,ha⟩
  refine ⟨number M x,hx,?_⟩
  intro y l
  obtain ⟨j,rfl⟩ := std y
  exact least j ((rel_absolute hM std arith j x).mp l)

def NoNonstandardBranch (p : Binary) : Prop :=
  ∀ M : Structure.{0,0,0,0} sig, Theory.Models M Z2 → ¬ StandardNumbers M →
    ∀ H : Real M, ¬ Branch p H

theorem all_models {p : Binary} (arith : Arithmetic p) (min : (sentence p).TrueIn fullModel) :
    History.Entails p ↔ NoNonstandardBranch p := by
  refine ⟨fun truth M hM _ => (minimum_iff hM p).mp (truth M hM),?_⟩
  intro no M hM
  by_cases h : StandardNumbers M
  · exact standard_transfer hM h arith min
  exact (minimum_iff hM p).mpr (no M hM h)

theorem historyProof {g : Binary} (ok : Primitive.Graph History.characteristic g) (m : Nat) :
    Nonempty (HilbertDerivation Z2 [] (sentence (History.comparisonAt g m))) ↔
      NoNonstandardBranch (History.comparisonAt g m) :=
  History.entails_iff.symm.trans
    (all_models (History.arithmeticAt ok m) (History.standardMinimum ok m))

#print axioms standard_transfer
#print axioms historyProof
end IHMS2.Internal
