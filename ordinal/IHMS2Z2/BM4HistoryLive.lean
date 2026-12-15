import IHMS2Z2.BM4HistoryTree
import IHMS2Z2.BM4InternalNumbers

/-! The only history test here is one bit at the parent.  Children are
    obtained by pushing an arbitrary number onto the reverse-coded path. -/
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

open DiagramColumns (below belowAt)
open StandardCertificateTrace (below_iff)

def bit (i : Nat) : Nat := (live i.unpair.1 i.unpair.2).toNat

theorem bitPrim : Nat.Primrec bit := by
  apply Primrec.nat_iff.mp
  exact ((Primrec.dom_bool Bool.toNat).comp (livePR.comp
    (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))).of_eq (fun _ => rfl)

theorem bitGraph : ∃ g : Binary, Primitive.Graph bit g := Primitive.ofPrimrec bitPrim

def pushAt {B F : SortContext sig} (y x : NT B F) : Formula sig B F :=
  .existsE N <| .existsE N <|
    .conj (Primitive.paired (numB (.there .here)) (x.weakenBound N |>.weakenBound N) (numB .here))
      (.equal (.app (σ := sig) Func.succ (.cons (numB .here) .nil))
        (y.weakenBound N |>.weakenBound N))

def growAt (g : Binary) (m : Nat) : Binary :=
  .conj (belowAt (numF (.there .here)) (numF .here)) <|
  .conj (pushAt (numF .here) (numF (.there .here))) <|
  .existsE N <| .conj (Primitive.paired (numeral m) (numF (.there .here)) (numB .here))
    (at₂ g (numB .here) (numeral 1))

theorem growth {M : Structure.{0,0,0,0} sig} {m : Nat} {g : Binary} {y x : Num M}
    (e : Rel (growAt g m) y x) : below x y :=
  (DiagramColumns.below_read _ _ _).mp e.1

theorem pushAt_read {B F} (η : Env fullModel B F) (y x : NT B F) :
    (pushAt y x).satisfies η ↔ ∃ i, y.eval η = child (x.eval η) i := by
  simp only [pushAt, Formula.satisfies, Primitive.paired_read, Term.eval_weakenBound]
  change (∃ i j : Nat, Nat.pair i (x.eval η) = j ∧ j.succ = y.eval η) ↔ _
  constructor
  · rintro ⟨i,_,rfl,e⟩
    exact ⟨i,e.symm⟩
  · rintro ⟨i,e⟩
    exact ⟨i,_,rfl,e.symm⟩

theorem grow_read {g : Binary} (ok : Primitive.Graph bit g) (m y x : Nat) :
    Rel (M := fullModel) (growAt g m) y x ↔ edge m y x := by
  simp only [CertifiedPresentation.Rel,growAt,Formula.satisfies,DiagramColumns.below_read,
    below_iff,pushAt_read,Primitive.paired_read,at₂_read,numeral_eval]
  change (x < y ∧ (∃ i, y = child x i) ∧ ∃ j : Nat, Nat.pair m x = j ∧
    Rel (M := fullModel) g j 1) ↔ _
  simp only [ok.2,bit,exists_eq_left',Nat.unpair_pair,Bool.toNat_eq_one]
  constructor
  · exact fun ⟨_,c,t⟩ => ⟨t,c⟩
  · rintro ⟨t,i,rfl⟩
    exact ⟨Nat.lt_succ_of_le (Nat.right_le_pair i x),⟨i,rfl⟩,t⟩

theorem grow_arith {g : Binary} (ok : Primitive.Graph bit g) (m : Nat) :
    Arithmetic (growAt g m) := by
  apply binaryArithmetic
  have pure {B F} (a b : NT B F) : numberQuantifiers (at₂ g a b) = true :=
    (nq_subst _ _).trans ok.1
  change numberQuantifiers (at₂ g _ _) = true
  exact pure ..

theorem grow_min {g : Binary} (ok : Primitive.Graph bit g) (m : Nat) :
    (sentence (growAt g m)).TrueIn fullModel := by
  apply (Item1CounterexampleSource.satisfies_iff_minimumSentence _ _ fullModel).mp
  apply (Item1CounterexampleSource.satisfies_iff_minimal _ _ fullModel).mpr
  change ∀ P : Real fullModel, (∃ x, member x P) →
    ∃ x, member x P ∧ ∀ y, Rel (growAt g m) y x → ¬ member y P
  intro P hp
  let s : Set Nat := {x | member (M := fullModel) x P}
  let x := (edge_wf m).wf.min s hp
  refine ⟨x,(edge_wf m).wf.min_mem s hp,fun y e hy => ?_⟩
  exact (edge_wf m).wf.not_lt_min s hy ((grow_read ok m y x).mp e)

#print axioms bitGraph
#print axioms grow_read
#print axioms grow_min

/-- Full histories need not be identified or compared in the object language.
    An arithmetic superrelation of the single-child edges suffices. -/
theorem edge_bound {m : Nat} {p : Binary} (arith : Arithmetic p)
    (d : HilbertDerivation Z2 [] (sentence p))
    (cover : ∀ y x : Nat, edge m y x → Rel (M := fullModel) p y x) :
    rowOrdinal m < z2Ordinal := by
  let cmd := closedCommand arith d (R := edge m) cover
  obtain ⟨r,_,inc⟩ := Item1IntrinsicSourceRanking.rankClosed bm4WellOrdered
    Item1IntrinsicDescriptorHeap.fullSupply externalP (proofCap arith d) _ cmd.1 cmd.2
  have b (x : Nat) : treeRank m x ≤ Ordinal.typein GeneratedStrictDescent (r x) := by
    induction x using (edge_wf m).wf.induction with
    | h x ih =>
      rw [treeRank, IsWellFounded.rank_eq]
      apply Ordinal.iSup_le
      intro y
      exact Order.succ_le_of_lt (lt_of_le_of_lt (ih _ y.property)
        ((Ordinal.typein_lt_typein _).mpr (inc y.property)))
  rw [← rootRank,z2_eq_bm4]
  exact lt_of_le_of_lt (b 0) (Ordinal.typein_lt_type _ _)

theorem growProof {g : Binary} (ok : Primitive.Graph bit g) (m : Nat) :
    Nonempty (HilbertDerivation Z2 [] (sentence (growAt g m))) ↔
      Internal.NoNonstandardBranch (growAt g m) :=
  entails_iff.symm.trans (Internal.all_models (grow_arith ok m) (grow_min ok m))

theorem equality_of_live (h : ∀ m, 2 ≤ m → ∃ g : Binary, Primitive.Graph bit g ∧
    Internal.NoNonstandardBranch (growAt g m)) : ihms2Ordinal = z2Ordinal := by
  apply equality_iff_remaining_rows.mpr
  intro m w
  obtain ⟨g,ok,s⟩ := h m w
  obtain ⟨d⟩ := (growProof ok m).mpr s
  exact edge_bound (grow_arith ok m) d (fun y x => (grow_read ok m y x).mpr)

#print axioms edge_bound
#print axioms growProof
#print axioms equality_of_live
end IHMS2.History
