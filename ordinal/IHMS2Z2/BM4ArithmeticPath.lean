import IHMS2Z2.BM4HistoryCritical

/-! Arithmetic paths in arbitrary arithmetic relations. Only correctness on
    ordinary natural numbers is needed to extract a Z2-provable copy. -/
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

open Internal Primrec

def lookup (n : Nat) : Nat :=
  ((Encodable.decode (α := List Nat) n.unpair.1).getD [])[n.unpair.2]?.getD 0

theorem lookupPR : Nat.Primrec lookup := by
  have a : Primrec (fun n : Nat => (Encodable.decode (α := List Nat) n.unpair.1).getD []) :=
    option_getD.comp (Primrec.decode.comp (Primrec.fst.comp unpair)) (const [])
  apply Primrec.nat_iff.mp
  exact option_getD.comp (list_getElem?.comp a (Primrec.snd.comp unpair)) (const 0)

theorem storePrefix (f : Nat → Nat) (n : Nat) :
    ∃ c : Nat, ∀ i, i ≤ n → lookup (Nat.pair c i) = f i := by
  refine ⟨Encodable.encode ((List.range (n+1)).map f),?_⟩
  intro i a
  simp [lookup,List.getElem?_range (Nat.lt_succ_of_le a)]

def entryAt (g : Binary) {B F} (c i x : NT B F) : Formula sig B F :=
  .existsE N <| .conj (Primitive.paired (c.weakenBound N) (i.weakenBound N) (numB .here))
    (at₂ g (numB .here) (x.weakenBound N))

theorem entry_read {g : Binary} (ok : Primitive.Graph lookup g)
    {B F} (c i x : NT B F) (η : Env fullModel B F) :
    (entryAt g c i x).satisfies η ↔
      lookup (Nat.pair (c.eval η) (i.eval η)) = x.eval η := by
  simp only [entryAt,Formula.satisfies,Primitive.paired_read,Term.eval_weakenBound,at₂_read]
  change (∃ t : Nat, Nat.pair (c.eval η) (i.eval η) = t ∧
    Rel (M := fullModel) g t (x.eval η)) ↔ _
  simp [ok.2]

theorem entry_numeric {g : Binary} (ok : Primitive.Graph lookup g)
    {B F} (c i x : NT B F) : numberQuantifiers (entryAt g c i x) = true := by
  change numberQuantifiers (at₂ g _ _) = true
  exact (nq_subst _ _).trans ok.1

def Runs (R : Nat → Nat → Prop) (x n : Nat) :=
  ∃ f : Nat → Nat, f 0 = x ∧ ∀ i, i < n → R (f (i+1)) (f i)

/-- An upper bound is witnessed by a length which cannot be achieved. -/
def blocks (g q : Binary) : Binary :=
  .neg <| .existsE N <|
    .conj (entryAt g (numB .here) (numeral 0) (numF .here)) <|
    .forallE N <| .imp (DiagramColumns.belowAt (numB .here) (numF (.there .here))) <|
      .existsE N <| .existsE N <|
        let c : NT [N,N,N,N] [N,N] := numB (.there (.there (.there .here)))
        let i : NT [N,N,N,N] [N,N] := numB (.there (.there .here))
        .conj (entryAt g c i (numB (.there .here))) <|
          .conj (entryAt g c (.app (σ := sig) Func.succ (.cons i .nil)) (numB .here))
            (at₂ q (numB .here) (numB (.there .here)))

theorem blocksPresents {g q : Binary} {R : Nat → Nat → Prop}
    (ok : Primitive.Graph lookup g) (b : Presents q R) :
    Presents (blocks g q) (fun x n => ¬ Runs R x n) := by
  constructor
  · have nn {B F} (a c : NT B F) :
        numberQuantifiers (at₂ q a c) = true := (nq_subst _ _).trans b.1
    have bb {B F} (a c : NT B F) : numberQuantifiers (DiagramColumns.belowAt a c) = true := rfl
    simp only [blocks,numberQuantifiers,N,entry_numeric ok,nn,bb,Bool.true_and]
  intro x n
  simp only [CertifiedPresentation.Rel,blocks,Formula.satisfies,entry_read ok,
    DiagramColumns.below_read,at₂_read]
  change (¬∃ c : Nat, lookup (Nat.pair c 0) = x ∧ ∀ i : Nat,
    DiagramColumns.below (M := fullModel) i n →
      ∃ u v : Nat, lookup (Nat.pair c i) = u ∧ lookup (Nat.pair c (i+1)) = v ∧
        Rel (M := fullModel) q v u) ↔ ¬Runs R x n
  simp only [StandardCertificateTrace.below_iff,b.2]
  apply not_congr
  constructor
  · rintro ⟨c,e,h⟩
    refine ⟨fun i => lookup (Nat.pair c i),e,?_⟩
    intro i l
    obtain ⟨u,v,rfl,rfl,k⟩ := h i l
    exact k
  rintro ⟨f,h,k⟩
  obtain ⟨c,hc⟩ := storePrefix f n
  refine ⟨c,(hc 0 (Nat.zero_le _)).trans h,fun i l =>
    ⟨_,_,hc i (Nat.le_of_lt l),hc (i+1) l,k i l⟩⟩

theorem run_zero {R : Nat → Nat → Prop} (x : Nat) : Runs R x 0 :=
  ⟨fun _ => x,rfl,fun _ l => False.elim (Nat.not_lt_zero _ l)⟩

theorem run_succ {R : Nat → Nat → Prop} {x n : Nat} :
    Runs R x (n+1) ↔ ∃ y, R y x ∧ Runs R y n := by
  constructor
  · rintro ⟨f,rfl,h⟩
    exact ⟨f 1,h 0 (Nat.succ_pos _),fun i => f (i+1),rfl,fun i l => h (i+1) (Nat.succ_lt_succ l)⟩
  rintro ⟨y,l,f,rfl,h⟩
  refine ⟨fun i => Nat.casesOn i x f,rfl,?_⟩
  intro i b
  cases i with
  | zero => exact l
  | succ i => exact h i (Nat.lt_of_succ_lt_succ b)

/-- No effectiveness condition is imposed on the map taking an input to
    a finite bound. The relation on edges itself must be arithmetic. -/
theorem provenBounded {q : Binary} {R : Nat → Nat → Prop} (b : Presents q R)
    (f : ∀ x, ∃ n, ¬ Runs R x n) : ProvenCover q := by
  obtain ⟨g,ok⟩ := Primitive.ofPrimrec lookupPR
  have a := blocksPresents ok b
  have s : Simulation fullModel q natOrder (blocks g q) := by
    constructor
    · intro x _ _
      obtain ⟨n,h⟩ := f x
      exact ⟨n,(a.2 _ _).mpr h⟩
    intro x y n l e
    have v : ¬Runs R x n := (a.2 x n).mp e
    change Nat at n
    cases n with
    | zero => exact False.elim (v (run_zero _))
    | succ k =>
      exact ⟨k,(order_read _ _).mpr ((StandardCertificateTrace.below_iff ..).mpr (Nat.lt_succ_self k)),
        (a.2 _ _).mpr fun w => v (run_succ.mpr ⟨_,(b.2 _ _).mp l,w⟩)⟩
  exact s.proven b.1 rfl a.1 order_proven

#print axioms lookupPR
#print axioms blocksPresents
#print axioms provenBounded

def Descends (m : Nat) (R : Nat → Nat → Prop) : Prop :=
  ∀ y x, R y x → MatLT (matrix m y) (matrix m x)

theorem runs_mono {R : Nat → Nat → Prop} {x n k : Nat} (l : n ≤ k) (s : Runs R x k) :
    Runs R x n := by
  obtain ⟨f,h,g⟩ := s
  exact ⟨f,h,fun i u => g i (Nat.lt_of_lt_of_le u l)⟩

theorem finiteBound {R : Nat → Nat → Prop} {P : Nat → Prop} (s : Set.Finite {y | P y})
    (g : ∀ y, P y → ∃ n, ¬ Runs R y n) : ∃ n, ∀ y, P y → ¬ Runs R y n := by
  suffices ∀ S : Set Nat, S.Finite → (∀ y ∈ S, ∃ n, ¬ Runs R y n) →
      ∃ n, ∀ y ∈ S, ¬ Runs R y n from this _ s g
  intro S h
  induction S, h using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨0,by simp⟩
  | @insert a S _ _ ih =>
    intro f
    obtain ⟨n,v⟩ := f a (Set.mem_insert _ _)
    obtain ⟨k,u⟩ := ih (fun y l => f y (Set.mem_insert_of_mem _ l))
    refine ⟨max n k,fun y hy t => ?_⟩
    rcases Set.mem_insert_iff.mp hy with rfl|z
    · exact v (runs_mono (le_max_left ..) t)
    exact u _ z (runs_mono (le_max_right ..) t)

theorem finiteHeight {R : Nat → Nat → Prop} {m : Nat} (h : Descends m R)
    (fin : ∀ x, {y | R y x}.Finite) (x : Nat) : ∃ n, ¬ Runs R x n := by
  by_contra fail
  obtain ⟨z,v,k⟩ := historyMinimum m (fun y => ¬∃ n, ¬ Runs R y n) ⟨x,fail⟩
  obtain ⟨n,w⟩ := finiteBound (P := fun y => R y z) (R := R) (fin z)
    (fun y l => Classical.byContradiction (k y (h y z l)))
  apply v
  refine ⟨n+1,fun e => ?_⟩
  obtain ⟨y,l,t⟩ := run_succ.mp e
  exact w y l t

theorem provenFinite {R : Nat → Nat → Prop} {m : Nat} {q : Binary}
    (b : Presents q R) (h : Descends m R) (fin : ∀ x, {y | R y x}.Finite) :
    ProvenCover q :=
  provenBounded b (finiteHeight h fin)

#print axioms finiteHeight
#print axioms provenFinite
end IHMS2.History
