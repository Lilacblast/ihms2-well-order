import Z2BM4.Equality

/-! A universal strict rank on finite forward diagrams.  There is no
    assumption that the input diagrams form a linear order, are generated
    arrays, or admit one canonical assignment of labels. -/

namespace IHMS2.DiagramRank
open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4 Z2BM4.CertifiedPresentation Z2BM4.CertificateSyntax
open Z2BM4.DiagramFormula (N NT)
open Z2BM4.DiagramColumns (Num Real below member pair)
open Item1IntrinsicSevenChallenger (sentence externalP)
open Item1IntrinsicZ2Ranking (proofCap closedCommand)
open Item1Reduction.Oracle (seedMatrix)

private abbrev bv {B F : SortContext sig} (i : Variable B N) : NT B F := .bvar i
private abbrev fv {B F : SortContext sig} (x : Variable F N) : NT B F := .fvar x
private abbrev wk {B F : SortContext sig} (t : NT B F) := t.weakenBound N

private def height {B F : SortContext sig} : Nat → NT B F
  | 0 => zeroAt
  | h+1 => succAt (height h)

variable {M : Structure.{0,0,0,0} sig}

private theorem readHeight {B F} (η : Env M B F) (h : Nat) :
    (height h).eval η = FormalEndpoint.number M h := by
  induction h with
  | zero => rfl
  | succ _ ih => exact congrArg DiagramColumns.succ ih

private def forwardAt {B F} (h : Nat) (w e : NT B F) : Formula sig B F :=
  .forallE N <| .imp (DiagramColumns.belowAt (bv .here) (height h)) <|
  .forallE N <| .imp (DiagramColumns.belowAt (bv .here) (wk (wk w))) <|
  .forallE N <| .imp (DiagramColumns.belowAt (bv .here) (wk (wk (wk w)))) <|
    let k := bv (.there (.there .here))
    let i := bv (.there .here)
    let j := bv .here
    .imp (markAt (wk (wk (wk e))) k i j) (DiagramColumns.belowAt i j)

private theorem readForward {B F} (h : Nat) (w e : NT B F) (η : Env M B F) :
    (forwardAt h w e).satisfies η ↔
      CertificateRank.Forward (FormalEndpoint.number M h) (w.eval η) (e.eval η) := by
  simp only [forwardAt,Formula.satisfies,DiagramColumns.below_read,mark_read,
    readHeight,wk,Term.eval_weakenBound]
  exact ⟨fun u k i j kh iw jw => u k kh i iw j jw,fun u k kh i iw j jw => u k i j kh iw jw⟩

/-- Only the source has to be forward. No restriction is imposed on a
    code that is never the source of a certified step. -/
def formula (h : Nat) : Binary :=
  .existsE N <| .existsE N <| .existsE N <| .existsE N <|
    let w := bv (.there (.there (.there .here)))
    let e := bv (.there (.there .here))
    let u := bv (.there .here)
    let f := bv .here
    .conj (.equal (fv .here) (DiagramColumns.pairAt u f)) <|
    .conj (.equal (fv (.there .here)) (DiagramColumns.pairAt w e)) <|
    .conj (forwardAt h w e) (acceptedAt (height h) w e u f)

theorem arithmetic (h : Nat) : Arithmetic (formula h) := by
  have fw {B F} (w e : NT B F) : Arithmetic (forwardAt h w e) :=
    ⟨rfl,below_arithmetic ..,rfl,below_arithmetic ..,rfl,below_arithmetic ..,
      beta_arithmetic ..,below_arithmetic ..⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,fw ..,accepted_arithmetic ..⟩

theorem read (h : Nat) (y x : Num M) :
    Rel (formula h) y x ↔ ∃ w e u f, y = pair u f ∧ x = pair w e ∧
      CertificateRank.Forward (FormalEndpoint.number M h) w e ∧
      Accepted (FormalEndpoint.number M h) w e u f := by
  simp only [CertifiedPresentation.Rel,formula,Formula.satisfies,readForward,accepted_read,readHeight]
  rfl

theorem entails (h : Nat) (M : Structure.{0,0,0,0} sig) (hM : Theory.Models M Z2) :
    (sentence (formula h)).TrueIn M := by
  apply (Item1CounterexampleSource.satisfies_iff_minimumSentence _ _ M).mp
  apply (Item1CounterexampleSource.satisfies_iff_minimal _ _ M).mpr
  change ∀ P : Real M, (∃ x, member x P) →
    ∃ x, member x P ∧ ∀ y, Rel (formula h) y x → ¬member y P
  obtain ⟨W,o,E,cap,wo,ord,rows,seed⟩ := CertificateRank.initial hM h
  obtain ⟨G,rank⟩ := CertificateRank.rankGraph hM W E (FormalEndpoint.number M h)
  intro P inh
  obtain ⟨x,xp⟩ := inh
  by_cases start : ∃ y, Rel (formula h) y x
  · obtain ⟨y,edge⟩ := start
    obtain ⟨w,e,_,_,_,eq,forward,_⟩ := (read h y x).mp edge
    obtain ⟨f,rep⟩ := seed w e forward
    apply DiagramRanking.minimum hM W wo (rank := G) _ P
      ⟨x,cap,xp,rep.inField,(rank x cap).mpr ⟨w,e,f,eq,rep⟩⟩
    intro a b _ ab c ca
    obtain ⟨v,l,g,rfl,r⟩ := (rank a b).mp ab
    obtain ⟨v',l',u,t,rfl,id,_,cert⟩ := (read h c _).mp ca
    obtain ⟨rfl,rfl⟩ := DiagramPairing.injective hM id
    obtain ⟨d,g',lt,r'⟩ := CertificateTraceSound.transfer hM wo ord rows r cert
    exact ⟨d,lt,(rank _ _).mpr ⟨u,t,g',rfl,r'⟩⟩
  exact ⟨x,xp,fun y e => False.elim (start ⟨y,e⟩)⟩

noncomputable def derivation (h : Nat) : HilbertDerivation Z2 [] (sentence (formula h)) :=
  NativeCompleteness.derive (entails h)

noncomputable def ceiling (h : Nat) := proofCap (arithmetic h) (derivation h) + 3

/-- The rank is defined on all numbers.  Only the implications associated
    with accepted certificates are used. -/
theorem ranked (h : Nat) :
    ∃ f : Nat → GeneratedArray,
      (∀ x, GeneratedStrictDescent (f x) (seedMatrix (ceiling h))) ∧
      ∀ {x y : Nat}, Rel (M := fullModel) (formula h) y x →
        GeneratedStrictDescent (f y) (f x) := by
  let cmd := closedCommand (arithmetic h) (derivation h)
    (R := Rel (M := fullModel) (formula h)) (fun _ _ e => e)
  exact Item1IntrinsicSourceRanking.rankClosed bm4WellOrdered
    Item1IntrinsicDescriptorHeap.fullSupply externalP (proofCap (arithmetic h) (derivation h))
    _ cmd.1 cmd.2

abbrev key (w e : Nat) : Nat := pair (M := fullModel) w e

theorem onCodes (h : Nat) :
    ∃ f : Nat → Nat → GeneratedArray,
      (∀ w e, GeneratedStrictDescent (f w e) (seedMatrix (ceiling h))) ∧
      ∀ {w e u t : Nat}, CertificateRank.Forward (M := fullModel) h w e →
        Accepted (M := fullModel) h w e u t → GeneratedStrictDescent (f u t) (f w e) := by
  have eq : FormalEndpoint.number fullModel h = (h : Nat) := by
    induction h with | zero => rfl | succ n ih => exact congrArg Nat.succ ih
  obtain ⟨f,bd,down⟩ := ranked h
  refine ⟨fun w e => f (key w e),fun _ _ => bd _,?_⟩
  intro w e u t fw ok
  apply down
  apply (read h _ _).mpr
  rw [eq]
  exact ⟨w,e,u,t,rfl,rfl,fw,ok⟩

#print axioms derivation
#print axioms onCodes

end IHMS2.DiagramRank
