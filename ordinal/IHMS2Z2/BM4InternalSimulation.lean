import IHMS2Z2.BM4InternalGuard

/-! Simulation by a possibly many-valued invariant. The local obligations
    only involve natural numbers, so they are checked in the standard model. -/
namespace IHMS2.Internal

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4 Z2BM4.CertifiedPresentation
open DiagramFormula (N S NT ST)
open DiagramColumns (Num Real column member columnAt zero succ)
variable {M : Structure.{0,0,0,0} sig}

open DiagramFormula (numberQuantifiers)
open Item1IntrinsicSevenChallenger (sentence)
open History (numB numF)

/-- Source p, target q. Only incoming nodes need initial states. -/
structure Simulation (M : Structure.{0,0,0,0} sig) (p q r : Binary) : Prop where
  start : ∀ x z : Num M, Rel p x z → ∃ a : Num M, Rel r x a
  step : ∀ x y a : Num M, Rel p y x → Rel r x a → ∃ b : Num M, Rel q b a ∧ Rel r y b

variable {p q r : Binary}

def startSentence (p r : Binary) : Sentence sig :=
  .forallE N <| .forallE N <|
    .imp (at₂ p (numB (.there .here)) (numB .here)) <|
    .existsE N (at₂ r (numB (.there (.there .here))) (numB .here))

def stepSentence (p q r : Binary) : Sentence sig :=
  .forallE N <| .forallE N <| .forallE N <|
    .imp (at₂ p (numB (.there .here)) (numB (.there (.there .here)))) <|
    .imp (at₂ r (numB (.there (.there .here))) (numB .here)) <|
    .existsE N <| .conj (at₂ q (numB .here) (numB (.there .here)))
      (at₂ r (numB (.there (.there .here))) (numB .here))

theorem sim_read :
    (Formula.conj (startSentence p r) (stepSentence p q r)).TrueIn M ↔ Simulation M p q r := by
  simp only [startSentence,stepSentence,Formula.TrueIn,Formula.satisfies,at₂_read]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.start,h.step⟩⟩

theorem sim_numeric (hp : numberQuantifiers p = true) (hq : numberQuantifiers q = true)
    (hr : numberQuantifiers r = true) :
    numberQuantifiers (.conj (startSentence p r) (stepSentence p q r)) = true := by
  have nn {B F} (v : Binary) (a b : NT B F) :
      numberQuantifiers (at₂ v a b) = numberQuantifiers v := nq_subst _ _
  simp only [startSentence,stepSentence,numberQuantifiers,N,nn,hp,hq,hr,Bool.true_and]

theorem Simulation.transfer (s : Simulation fullModel p q r)
    (hp : numberQuantifiers p = true) (hq : numberQuantifiers q = true)
    (hr : numberQuantifiers r = true) (h : Accurate M) : Simulation M p q r :=
  sim_read.mp (h _ ⟨sim_numeric hp hq hr,sim_read.mpr s⟩)

private def shadow (r : Binary) : OpenFormula sig [N,S] :=
  .existsE N <| .conj (.rel () (.cons (numB .here) (.cons (.fvar (.there .here)) .nil)))
    (at₂ r (numB .here) (numF .here))

theorem image_real (hM : Theory.Models M Z2) (r : Binary) (P : Real M) :
    ∃ Q : Real M, ∀ a, member a Q ↔ ∃ x, member x P ∧ Rel r x a := by
  obtain ⟨Q,u⟩ := DiagramColumns.comprehension_read (shadow r) (hM _ (.comprehension _))
    ((Env.empty (M := M)).pushFree P)
  refine ⟨Q,fun a => (u a).trans ?_⟩
  simp only [shadow,Formula.satisfies,at₂_read]
  rfl

theorem Simulation.minimum (s : Simulation M p q r) (hM : Theory.Models M Z2)
    (ok : (sentence q).TrueIn M) : (sentence p).TrueIn M := by
  apply (minimum_iff hM p).mpr
  intro H b
  obtain ⟨P,u⟩ := rangeSet hM H
  have more (x) (hx : member x P) : ∃ y, member y P ∧ Rel p y x := by
    obtain ⟨i,hx'⟩ := (u x).mp hx
    obtain ⟨y,hy,_⟩ := b.1 (succ i)
    exact ⟨y,(u y).mpr ⟨_,hy⟩,b.2 _ _ _ hx' hy⟩
  obtain ⟨Q,v⟩ := image_real hM r P
  obtain ⟨x,hx,_⟩ := b.1 (zero M)
  obtain ⟨y,hy,yx⟩ := more x ((u x).mpr ⟨_,hx⟩)
  obtain ⟨a,ya⟩ := s.start y x yx
  have bad (c) (hc : member c Q) : ∃ d, member d Q ∧ Rel q d c := by
    obtain ⟨i,hi,ic⟩ := (v c).mp hc
    obtain ⟨j,hj,ji⟩ := more i hi
    obtain ⟨d,dc,jd⟩ := s.step _ _ _ ji ic
    exact ⟨d,(v d).mpr ⟨j,hj,jd⟩,dc⟩
  obtain ⟨Y,d,_⟩ := descend hM q Q ⟨a,(v a).mpr ⟨y,hy,ya⟩⟩ bad
  exact (minimum_iff hM q).mp ok Y d

theorem Simulation.proven (s : Simulation fullModel p q r) (hp : numberQuantifiers p = true)
    (hq : numberQuantifiers q = true) (hr : numberQuantifiers r = true) (d : ProvenCover q) :
    ProvenCover p := by
  apply (cover_iff_copy hp).mpr
  apply (provenCopy_iff hp).mpr
  exact fun _ hM a => (s.transfer hp hq hr a).minimum hM (d.min hq hM a)

#print axioms Simulation.transfer
#print axioms Simulation.minimum
#print axioms Simulation.proven
end IHMS2.Internal
