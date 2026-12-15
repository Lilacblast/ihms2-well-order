import IHMS2Z2.BM4HistoryCode
import IHMS2Z2.BM4OrdinalComparison

/-! One arithmetic graph for all history comparisons. The graph is specified
    in the standard model. A derivation of minimum is a separate hypothesis. -/
namespace IHMS2.History

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4 Z2BM4.CertifiedPresentation
open DiagramFormula (N S NT numberQuantifiers)
open Item1IntrinsicArithmeticLeaves (Arithmetic)

def characteristic (i : Nat) : Nat :=
  (test i.unpair.1 i.unpair.2.unpair.1 i.unpair.2.unpair.2).toNat

theorem primitive : Nat.Primrec characteristic := by
  have input : Primrec (fun i : Nat => (i.unpair.1, i.unpair.2.unpair)) :=
    (Primrec.fst.comp Primrec.unpair).pair (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  apply Primrec.nat_iff.mp
  exact ((Primrec.dom_bool Bool.toNat).comp (testPR.comp input)).of_eq (fun _ => rfl)

theorem graphExists : ∃ g : Binary, Primitive.Graph characteristic g :=
  Primitive.ofPrimrec primitive

abbrev numeral {B F : SortContext sig} : Nat → NT B F
  | 0 => .app (σ := sig) Func.zero .nil
  | n+1 => .app (σ := sig) Func.succ (.cons (numeral n) .nil)

theorem numeral_eval {B F} (η : Env fullModel B F) (n : Nat) :
    (numeral n).eval η = (n : Nat) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

abbrev numB {B F : SortContext sig} (v : Variable B N) : NT B F := .bvar v
abbrev numF {B F : SortContext sig} (v : Variable F N) : NT B F := .fvar v

/-- Instantiate the row parameter outside the theory. -/
def comparisonAt (g : Binary) (m : Nat) : Binary :=
  .existsE N <| .existsE N <|
    .conj (Primitive.paired (numF .here) (numF (.there .here)) (numB (.there .here))) <|
    .conj (Primitive.paired (numeral m) (numB (.there .here)) (numB .here))
      (at₂ g (numB .here) (numeral 1))

theorem readAt {g : Binary} (ok : Primitive.Graph characteristic g) (m u v : Nat) :
    Rel (M := fullModel) (comparisonAt g m) u v ↔ Columns.MatLT (matrix m u) (matrix m v) := by
  rw [← testIff]
  simp only [CertifiedPresentation.Rel,comparisonAt,Formula.satisfies,Primitive.paired_read,at₂_read,numeral_eval]
  change (∃ i j : Nat, Nat.pair u v = i ∧ Nat.pair m i = j ∧
    Rel (M := fullModel) g j 1) ↔ _
  simp [ok.2, characteristic]

private theorem onlyNums {C : SortContext sig} (good : S ∉ C) (v : Variable C S) : False := by
  induction C with
  | nil => cases v
  | cons t C ih =>
    cases v with
    | here => exact good List.mem_cons_self
    | there v => exact ih (fun h => good (List.mem_cons_of_mem _ h)) v

private theorem noSet {B F : SortContext sig} (hb : S ∉ B) (hf : S ∉ F)
    (t : Term sig B F S) : False := by
  match t with
  | .bvar v => exact onlyNums hb v
  | .fvar v => exact onlyNums hf v

private theorem numerical {B F : SortContext sig} (φ : Formula sig B F)
    (hb : S ∉ B) (hf : S ∉ F) (ok : numberQuantifiers φ = true) : Arithmetic φ := by
  induction φ with
  | truth | falsum => trivial
  | rel r ts => match ts with | .cons _ (.cons X .nil) => exact (noSet hb hf X).elim
  | @equal _ _ s x y => cases s with | num => rfl | set => exact (noSet hb hf x).elim
  | neg _ ih => exact ih hb hf ok
  | imp _ _ il ir | conj _ _ il ir | disj _ _ il ir | iff _ _ il ir =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨il hb hf l, ir hb hf r⟩
  | forallE s _ ih | existsE s _ ih =>
    cases s with
    | set => cases ok
    | num =>
      refine ⟨rfl,ih ?_ hf ok⟩
      simpa [N,S] using hb

theorem binaryArithmetic {g : Binary} (num : numberQuantifiers g = true) : Arithmetic g :=
  numerical g (by simp) (by simp [S,N]) num

theorem arithmeticAt {g : Binary} (ok : Primitive.Graph characteristic g) (m : Nat) :
    Arithmetic (comparisonAt g m) := by
  apply binaryArithmetic
  have pure {B F} (a b : NT B F) : numberQuantifiers (at₂ g a b) = true :=
    (nq_subst _ _).trans ok.1
  change numberQuantifiers (at₂ g _ _) = true
  exact pure ..

#print axioms graphExists
#print axioms readAt
#print axioms arithmeticAt
end IHMS2.History
