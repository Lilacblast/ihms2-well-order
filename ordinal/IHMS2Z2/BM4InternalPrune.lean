import IHMS2Z2.BM4InternalPeel

/-! Remove intervals covered by an already terminating subrelation.
    This argument takes place in arbitrary (possibly nonstandard) models.
    The relations need not separate different codes for the same element. -/
namespace IHMS2.Internal

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4 Z2BM4.CertifiedPresentation
open DiagramFormula (N S NT ST)
open DiagramColumns (Num Real column member columnAt zero succ)
variable {M : Structure.{0,0,0,0} sig}

open History (numB numF)
open DiagramFormula (numberQuantifiers)
open Item1IntrinsicSevenChallenger (sentence)

variable {p q : Binary}

def prune (p q : Binary) : Binary :=
  .conj p <| .forallE N <| .imp (at₂ q (numB .here) (numF (.there .here)))
    (at₂ p (numB .here) (numF .here))

theorem prune_read (p q : Binary) (y x : Num M) :
    Rel (prune p q) y x ↔ Rel p y x ∧ ∀ z, Rel q z x → Rel p z y := by
  simp only [prune,CertifiedPresentation.Rel,Formula.satisfies,at₂_read]
  rfl

theorem prune_numeric (hp : numberQuantifiers p = true) (hq : numberQuantifiers q = true) :
    numberQuantifiers (prune p q) = true := by
  have u {B F} (r : Binary) (a b : NT B F) :
      numberQuantifiers (at₂ r a b) = numberQuantifiers r := nq_subst _ _
  simp only [prune,numberQuantifiers,N,u,hp,hq,Bool.true_and]

structure WeakOrder (M : Structure.{0,0,0,0} sig) (p : Binary) : Prop where
  trans : ∀ x y z : Num M, Rel p x y → Rel p y z → Rel p x z
  split : ∀ x y z : Num M, Rel p x y → Rel p x z ∨ Rel p z y

private def weakLaw (p : Binary) : Sentence sig :=
  .forallE N <| .forallE N <| .forallE N <|
    let x : NT [N,N,N] [] := numB (.there (.there .here))
    let y := numB (B := [N,N,N]) (F := []) (.there .here)
    let z := numB (B := [N,N,N]) (F := []) .here
    .imp (at₂ p x y) <| .conj (.imp (at₂ p y z) (at₂ p x z))
      (.disj (at₂ p x z) (at₂ p z y))

private theorem weak_read : (weakLaw p).TrueIn M ↔ WeakOrder M p := by
  simp only [weakLaw,Formula.TrueIn,Formula.satisfies,at₂_read]
  exact ⟨fun h => ⟨fun x y z k => (h x y z k).1,fun x y z k => (h x y z k).2⟩,
    fun h x y z k => ⟨h.trans x y z k,h.split x y z k⟩⟩

theorem WeakOrder.transfer (s : WeakOrder fullModel p) (hp : numberQuantifiers p = true)
    (a : Accurate M) : WeakOrder M p := by
  have u {B F} (x y : NT B F) :
      numberQuantifiers (at₂ p x y) = true := (nq_subst _ _).trans hp
  exact weak_read.mp (a _ ⟨by simp only [weakLaw,numberQuantifiers,N,u,Bool.true_and],
    weak_read.mpr s⟩)

def Critical (p q : Binary) (x : Num M) :=
  Bad p x ∧ ∀ z, Rel q z x → ¬ Bad p z

theorem criticalSet (hM : Theory.Models M Z2) (p q : Binary) :
    ∃ K : Real M, ∀ x, member x K ↔ Critical p q x := by
  obtain ⟨B,b⟩ := badSet hM p
  obtain ⟨K,k⟩ := firstSet hM B q
  refine ⟨K,?_⟩
  intro x
  simp only [k,b,Critical]
  exact and_congr_right fun _ => ⟨fun h y g v => h y v g,fun h y v g => h y g v⟩

private def cutAt (p : Binary) : OpenFormula sig [N,N,S] :=
  .conj (.rel () (.cons (numF .here) (.cons (.fvar (.there (.there .here))) .nil)))
    (at₂ p (numF .here) (numF (.there .here)))

theorem lowerSet (hM : Theory.Models M Z2) (p : Binary) (P : Real M) (x : Num M) :
    ∃ K : Real M, ∀ y, member y K ↔ member y P ∧ Rel p y x := by
  obtain ⟨K,k⟩ := DiagramColumns.comprehension_read (cutAt p)
    (hM _ (.comprehension _)) (((Env.empty (M := M)).pushFree P).pushFree x)
  refine ⟨K,fun y => (k y).trans ?_⟩
  simp only [cutAt,Formula.satisfies,at₂_read]
  rfl

theorem bad_critical_of_closed (hM : Theory.Models M Z2)
    (sub : ∀ z y x : Num M, Rel q z y → Rel p y x → Rel p z x) (f : (sentence q).TrueIn M)
    {x : Num M} (hx : Bad p x) :
    ∃ y, Critical p q y ∧ Rel p y x := by
  obtain ⟨B,b⟩ := badSet hM p
  obtain ⟨U,u⟩ := lowerSet hM p B x
  obtain ⟨y,hy,lt⟩ := hx.next
  have ne := (u _).mpr ⟨(b _).mpr hy,lt⟩
  by_contra fail
  apply (minimum_cut hM q).mp f y
  refine ⟨U,ne,?_⟩
  intro z hz
  obtain ⟨v,w⟩ := (u z).mp hz
  by_contra no
  apply fail
  refine ⟨z,⟨(b z).mp v,?_⟩,w⟩
  intro t l ht
  exact no ⟨t,(u t).mpr ⟨(b t).mpr ht,sub t z x l w⟩,l⟩

theorem bad_critical (hM : Theory.Models M Z2) (s : WeakOrder M p)
    (sub : ∀ z y : Num M, Rel q z y → Rel p z y) (f : (sentence q).TrueIn M)
    {x : Num M} (hx : Bad p x) :
    ∃ y, Critical p q y ∧ Rel p y x :=
  bad_critical_of_closed hM (fun _ _ _ e l => s.trans _ _ _ (sub _ _ e) l) f hx

theorem Critical.step (hM : Theory.Models M Z2) (s : WeakOrder M p)
    {y x : Num M} (c : Critical p q x) (b : Bad p y) (l : Rel p y x) :
    Rel (prune p q) y x := by
  obtain ⟨v,hv,lt⟩ := b.next
  refine (prune_read ..).mpr ⟨l,fun z hz => ?_⟩
  exact (s.split _ _ z lt).resolve_left fun vz => c.2 z hz (hv.up hM vz)

theorem critical_bad (hM : Theory.Models M Z2) (s : WeakOrder M p)
    (sub : ∀ z y : Num M, Rel q z y → Rel p z y) (f : (sentence q).TrueIn M)
    {x : Num M} (hx : Critical p q x) : Bad (prune p q) x := by
  obtain ⟨K,k⟩ := criticalSet hM p q
  refine ⟨K,(k x).mpr hx,?_⟩
  intro a ha
  have ca := (k a).mp ha
  obtain ⟨y,cy,l⟩ := bad_critical hM s sub f ca.1
  exact ⟨y,(k y).mpr cy,ca.step hM s cy.1 l⟩

theorem prune_cut (hM : Theory.Models M Z2) (s : WeakOrder M p)
    (sub : ∀ z y : Num M, Rel q z y → Rel p z y) (f : (sentence q).TrueIn M)
    (x : Num M) : Bad p x ↔ ∃ y, Rel p y x ∧ Bad (prune p q) y := by
  constructor
  · intro h
    obtain ⟨y,c,l⟩ := bad_critical hM s sub f h
    exact ⟨y,l,critical_bad hM s sub f c⟩
  rintro ⟨y,lt,K,k,g⟩
  apply Bad.up (y := y) _ hM lt
  refine ⟨K,k,?_⟩
  intro z hz
  obtain ⟨v,u,l⟩ := g z hz
  exact ⟨v,u,((prune_read ..).mp l).1⟩

theorem ProvenCover.sub (a : ProvenCover p) (f : Refines q p) : ProvenCover q := by
  obtain ⟨r,k,s,h⟩ := a
  exact ⟨r,k,fun i j g => s i j (f i j g),h⟩

theorem proven_prune (s : WeakOrder fullModel p)
    (hp : numberQuantifiers p = true) (hq : numberQuantifiers q = true)
    (sub : Refines q p) : ProvenCover p ↔ ProvenCover q ∧ ProvenCover (prune p q) := by
  constructor
  · exact fun a => ⟨a.sub sub,a.sub fun i j e => ((prune_read ..).mp e).1⟩
  rintro ⟨d,e⟩
  apply (cover_iff_copy hp).mpr
  apply (provenCopy_iff hp).mpr
  intro M hM acc
  apply (minimum_cut hM p).mpr
  intro x hx
  obtain ⟨y,_,bad⟩ := (prune_cut hM (s.transfer hp acc) (acc.refines hq hp sub)
    (d.min hq hM acc) x).mp hx
  exact (minimum_cut hM _).mp (e.min (prune_numeric hp hq) hM acc) y bad

#print axioms WeakOrder.transfer
#print axioms critical_bad
#print axioms prune_cut
#print axioms proven_prune
end IHMS2.Internal
