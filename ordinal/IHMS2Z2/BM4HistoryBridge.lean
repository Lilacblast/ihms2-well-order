import IHMS2Z2.BM4HistoryLive

/-! Arithmetic comparisons between the two codings, using a common
    width of m+1 rows. This also handles the apex and m = 0. -/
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

open Engine Primrec

def Presents (r : Binary) (R : Nat → Nat → Prop) : Prop :=
  numberQuantifiers r = true ∧ ∀ i j : Nat, Rel (M := fullModel) r i j ↔ R i j

theorem presentsBool {f : Nat → Nat → Bool} (h : Primrec₂ f) :
    ∃ r : Binary, Presents r (fun x y => f x y = true) := by
  let c := fun n : Nat => (f n.unpair.1 n.unpair.2).toNat
  have hc : Nat.Primrec c := by
    apply Primrec.nat_iff.mp
    exact ((dom_bool Bool.toNat).comp (h.comp (fst.comp unpair) (snd.comp unpair))).of_eq
      (fun _ => rfl)
  obtain ⟨g,u⟩ := Primitive.ofPrimrec hc
  let r : Binary := .existsE N <| .conj (Primitive.paired (numF .here)
    (numF (.there .here)) (numB .here)) (at₂ g (numB .here) (numeral 1))
  refine ⟨r,?_,?_⟩
  · have pure {B F} (a b : NT B F) : numberQuantifiers (at₂ g a b) = true :=
      (nq_subst _ _).trans u.1
    change numberQuantifiers (at₂ g _ _) = true
    exact pure ..
  intro i j
  simp only [CertifiedPresentation.Rel,r,Formula.satisfies,Primitive.paired_read,at₂_read]
  change (∃ w : Nat, Nat.pair i j = w ∧ Rel (M := fullModel) g w 1) ↔ _
  simp [u.2,c]

theorem blockPR {A : Nat → Columns.Matrix} {m : Nat} (h : Primrec (fun i => pack m (A i))) :
    Primrec (fun i => block m (A i)) := by
  refine (list_flatten.comp (list_map (g := fun _ v => 0 :: v) h
    (list_cons.comp (const 0) snd))).of_eq ?_
  intro i
  simp [pack,block,Function.comp_def]

theorem pointBlock (m : Nat) : Primrec (fun i => block (m+1) (point m i)) :=
  blockPR ((tracePR.comp (const m) Primrec.id).of_eq (fun i => (trace_valid m i).2.2))

theorem matrixWide (m : Nat) : Primrec (fun i => block (m+1) (matrix m i)) := by
  apply blockPR
  have d : Primrec (data m) := dataPR.comp (const m) Primrec.id
  apply ((gridOfData d).columns (const (m+1)) (const 0) (list_length.comp d)).of_eq
  intro i
  exact congrArg (pack (m+1)) (colsOfLength (L := matrix m i) (by simp [matrix,Engine.read]))

theorem bridge {m : Nat} {A B : Nat → Columns.Matrix}
    (u : Primrec (fun i => block m (A i))) (v : Primrec (fun i => block m (B i)))
    (a : ∀ i, Below m (A i)) (b : ∀ j, Below m (B j)) :
    ∃ r : Binary, Presents r (fun i j => ¬ MatLT (B j) (A i)) := by
  have h : Primrec₂ (fun i j => !(vLT (block m (B j)) (block m (A i)))) :=
    (dom_bool Bool.not).comp (lex (v.comp snd) (u.comp fst))
  obtain ⟨r,hp,k⟩ := presentsBool h
  refine ⟨r,hp,fun i j => (k i j).trans ?_⟩
  change (!vLT _ _) = true ↔ ¬ MatLT (B j) (A i)
  rw [← flatSign (b j) (a i)]
  simp

theorem matrixBelow (m i : Nat) : Below (m+1) (matrix m i) :=
  fun c hc j hj => (certified m i).2.1 c hc j (by omega)

theorem intoTree (m : Nat) : ∃ r : Binary,
    Presents r (fun i j => ¬ MatLT (point m j) (matrix m i)) :=
  bridge (matrixWide m) (pointBlock m) (matrixBelow m) (fun j => (trace_valid m j).2.1.bound)

theorem outOfTree (m : Nat) : ∃ r : Binary,
    Presents r (fun i j => ¬ MatLT (matrix m j) (point m i)) :=
  bridge (pointBlock m) (matrixWide m) (fun j => (trace_valid m j).2.1.bound) (matrixBelow m)

#print axioms presentsBool
#print axioms intoTree
#print axioms outOfTree

theorem point_le (m x : Nat) : ¬ MatLT (start m) (point m x) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    cases x with
    | zero => rw [point_root]; exact matIrrefl
    | succ x =>
      let z := x.unpair.2
      have b := ih z (Nat.lt_succ_of_le (Nat.unpair_right_le x))
      rw [show x+1 = child z x.unpair.1 by rw [child,show Nat.pair x.unpair.1 z = x from Nat.pair_unpair x]]
      by_cases e : point m z = []
      · have a := point_child m z x.unpair.1
        rw [e] at a
        rw [Option.some.inj (a.unique (.zero _)),← e]
        exact b
      have l : MatLT (point m (child z x.unpair.1)) (point m z) :=
        edge_lt (m := m) (y := child z x.unpair.1) (x := z) ⟨(live_iff _ _).mpr e,x.unpair.1,rfl⟩
      exact fun t => b (matTrans t l)

theorem inLayer {m x z : Nat} (h : edge m x z) : ∃ i, matrix m i = point m x := by
  have u := (trace_valid m x).1
  apply onto u
  apply (Crown.rowSegment u _).mpr
  have l : MatLT (point m x) (point m z) := edge_lt h
  rcases (matTri (start m) (point m z)).resolve_left (point_le _ _) with e|g
  · rw [← e] at l
    exact l
  exact matTrans l g

#print axioms inLayer
end IHMS2.History
