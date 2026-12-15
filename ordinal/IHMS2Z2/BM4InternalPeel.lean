import IHMS2Z2.BM4InternalCut
import IHMS2Z2.BM4InternalSimulation

/-! In an arbitrary model, a persistent family of nonincreasing words
    has a persistent family of leading letters. No bound on word lengths
    and no assumption of standard lengths is used. -/
namespace IHMS2.Internal

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4 Z2BM4.CertifiedPresentation
open DiagramFormula (N S NT ST)
open DiagramColumns (Num Real column member columnAt zero succ)
variable {M : Structure.{0,0,0,0} sig}


open DiagramColumns (below)
open History (numB numF)
open Item1IntrinsicSevenChallenger (sentence)

variable {p h t l : Binary}

/-- p compares words, h their heads, t relates a word to a tail,
    and l gives a size. Tails and sizes may be many-valued. -/
structure Peel (M : Structure.{0,0,0,0} sig) (p h t l : Binary) : Prop where
  measured : ∀ x : Num M, ∃ n, Rel l x n
  drops : ∀ x y n : Num M, Rel p y x → Rel l x n →
    ∃ u k, Rel t x u ∧ Rel l u k ∧ below k n
  order : ∀ z y x : Num M, Rel p y x → Rel h z y → Rel h z x
  sorted : ∀ z x u : Num M, Rel t x u → Rel h z u → Rel h z x
  compare : ∀ y x u : Num M, Rel p y x → ¬ Rel h y x → Rel t x u →
    ∃ v, Rel t y v ∧ Rel p v u

private def firstHeads (h : Binary) : OpenFormula sig [N,S] :=
  .conj (.rel () (.cons (numF .here) (.cons (.fvar (.there .here)) .nil))) <|
    .forallE N <| .imp (.rel () (.cons (numB .here) (.cons (.fvar (.there .here)) .nil)))
      (.neg (at₂ h (numB .here) (numF .here)))

theorem firstSet (hM : Theory.Models M Z2) (B : Real M) (h : Binary) :
    ∃ K : Real M, ∀ x, member x K ↔
      member x B ∧ ∀ y, member y B → ¬Rel h y x := by
  obtain ⟨K,v⟩ := DiagramColumns.comprehension_read (firstHeads h) (hM _ (.comprehension _))
    ((Env.empty (M := M)).pushFree B)
  refine ⟨K,fun x => (v x).trans ?_⟩
  simp only [firstHeads,Formula.satisfies,at₂_read]
  rfl

theorem minSize (hM : Theory.Models M Z2) (K : Real M) (l : Binary)
    (u : ∀ x : Num M, ∃ n, Rel l x n) (inh : ∃ x, member x K) :
    ∃ x n, member x K ∧ Rel l x n ∧
      ∀ y k, member y K → Rel l y k → ¬below k n := by
  obtain ⟨L,e⟩ := image_real hM l K
  obtain ⟨a,ha⟩ := inh
  obtain ⟨m,v⟩ := u a
  obtain ⟨n,hn,z⟩ := FirstGap.leastNumber hM L ⟨m,(e _).mpr ⟨a,ha,v⟩⟩
  obtain ⟨x,b,r⟩ := (e n).mp hn
  exact ⟨x,n,b,r,fun y k f g smaller => z k smaller ((e _).mpr ⟨y,f,g⟩)⟩

/-- If the bad words had any least head, all their tails at that head
    would still be bad, contradicting the shortest member at that head. -/
theorem Peel.persistent (s : Peel M p h t l) (hM : Theory.Models M Z2)
    (B : Real M) (b : ∀ x, member x B ↔ Bad p x) : Persistent h B := by
  intro a ha
  by_contra fail
  obtain ⟨K,k⟩ := firstSet hM B h
  have ka : member a K :=
    (k _).mpr ⟨ha,fun y hy lt => fail ⟨y,hy,lt⟩⟩
  have down (x : Num M) (hx : member x K) :
      ∃ y, member y K ∧ Rel p y x ∧ ¬Rel h y x := by
    obtain ⟨bx,no⟩ := (k _).mp hx
    obtain ⟨y,by',lt⟩ := ((b x).mp bx).next
    have yb := (b y).mpr by'
    exact ⟨y,(k _).mpr ⟨yb,fun z hz e => no _ hz (s.order _ _ _ lt e)⟩,lt,no _ yb⟩
  obtain ⟨Q,q⟩ := image_real hM t K
  have tailBad : Persistent p Q := by
    intro u hu
    obtain ⟨x,hx,xu⟩ := (q u).mp hu
    obtain ⟨y,hy,yx,eq⟩ := down x hx
    obtain ⟨v,yv,vu⟩ := s.compare _ _ _ yx eq xu
    exact ⟨v,(q _).mpr ⟨y,hy,yv⟩,vu⟩
  obtain ⟨x,n,hx,xn,short⟩ := minSize hM K l s.measured ⟨a,ka⟩
  obtain ⟨y,_,yx,_⟩ := down x hx
  obtain ⟨u,j,xu,uj,sm⟩ := s.drops _ _ _ yx xn
  have bad : member u B := (b u).mpr ⟨Q,(q _).mpr ⟨_,hx,xu⟩,tailBad⟩
  have ku := (k u).mpr ⟨bad,fun z hz e => ((k _).mp hx).2 z hz (s.sorted _ _ _ xu e)⟩
  exact short _ _ ku uj sm

theorem Peel.bad (s : Peel M p h t l) (hM : Theory.Models M Z2) {x : Num M}
    (hx : Bad p x) : Bad h x := by
  obtain ⟨B,b⟩ := badSet hM p
  exact ⟨B,(b x).mpr hx,s.persistent hM B b⟩

theorem Peel.minimum (s : Peel M p h t l) (hM : Theory.Models M Z2)
    (v : (sentence h).TrueIn M) : (sentence p).TrueIn M :=
  (minimum_cut hM p).mpr fun x hx => (minimum_cut hM h).mp v x (s.bad hM hx)

#print axioms Peel.persistent
#print axioms Peel.minimum

open DiagramFormula (numberQuantifiers)

private abbrev all3 (f : NT [N,N,N] [] → NT [N,N,N] [] → NT [N,N,N] [] →
    Formula sig [N,N,N] []) : Sentence sig :=
  .forallE N <| .forallE N <| .forallE N <|
    f (numB (.there (.there .here))) (numB (.there .here)) (numB .here)

private abbrev wk {B F} (x : NT B F) := x.weakenBound N

def peelLaw (p h t l : Binary) : Sentence sig :=
  .conj (.forallE N (.existsE N (at₂ l (numB (.there .here)) (numB .here)))) <|
  .conj (all3 fun x y n => .imp (at₂ p y x) <| .imp (at₂ l x n) <|
    .existsE N <| .existsE N <| .conj (at₂ t (wk (wk x)) (numB (.there .here)))
      (.conj (at₂ l (numB (.there .here)) (numB .here))
        (DiagramColumns.belowAt (numB .here) (wk (wk n))))) <|
  .conj (all3 fun z y x => .imp (at₂ p y x) (.imp (at₂ h z y) (at₂ h z x))) <|
  .conj (all3 fun z x u => .imp (at₂ t x u) (.imp (at₂ h z u) (at₂ h z x))) <|
    all3 fun y x u => .imp (at₂ p y x) <| .imp (.neg (at₂ h y x)) <|
      .imp (at₂ t x u) <| .existsE N <| .conj (at₂ t (wk y) (numB .here))
        (at₂ p (numB .here) (wk u))

theorem peel_read : (peelLaw p h t l).TrueIn M ↔ Peel M p h t l := by
  simp only [peelLaw,all3,Formula.TrueIn,Formula.satisfies,at₂_read,
    DiagramColumns.below_read,wk,Term.eval_weakenBound]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,
    fun f => ⟨f.measured,f.drops,f.order,f.sorted,f.compare⟩⟩

theorem peel_numeric (hp : numberQuantifiers p = true) (hh : numberQuantifiers h = true)
    (ht : numberQuantifiers t = true) (hl : numberQuantifiers l = true) :
    numberQuantifiers (peelLaw p h t l) = true := by
  have nn {B F} (v : Binary) (a b : NT B F) :
      numberQuantifiers (at₂ v a b) = numberQuantifiers v := nq_subst _ _
  have bb {B F} (a b : NT B F) : numberQuantifiers (DiagramColumns.belowAt a b) = true := rfl
  simp only [peelLaw,all3,numberQuantifiers,N,bb,nn,hp,hh,ht,hl,Bool.true_and]

theorem Peel.transfer (s : Peel fullModel p h t l)
    (hp : numberQuantifiers p = true) (hh : numberQuantifiers h = true)
    (ht : numberQuantifiers t = true) (hl : numberQuantifiers l = true)
    (a : Accurate M) : Peel M p h t l :=
  peel_read.mp (a _ ⟨peel_numeric hp hh ht hl,peel_read.mpr s⟩)

theorem Peel.proven (s : Peel fullModel p h t l)
    (hp : numberQuantifiers p = true) (hh : numberQuantifiers h = true)
    (ht : numberQuantifiers t = true) (hl : numberQuantifiers l = true)
    (a : ProvenCover h) : ProvenCover p := by
  apply (cover_iff_copy hp).mpr
  apply (provenCopy_iff hp).mpr
  exact fun _ hM v => (s.transfer hp hh ht hl v).minimum hM (a.min hh hM v)

#print axioms Peel.transfer
#print axioms Peel.proven
end IHMS2.Internal
