import IHMS2Z2.BM4InternalGuard

/-! The bad part of an internal relation is itself a model real.  It is
    the greatest post-fixed point of the predecessor operator. -/
namespace IHMS2.Internal

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4 Z2BM4.CertifiedPresentation
open DiagramFormula (N S NT ST)
open DiagramColumns (Num Real column member columnAt zero succ)
variable {M : Structure.{0,0,0,0} sig}

private abbrev fn {B F : SortContext sig} (i : Variable F N) : NT B F := .fvar i
private abbrev fs {B F : SortContext sig} (i : Variable F S) : ST B F := .fvar i
private abbrev bn {B F : SortContext sig} (i : Variable B N) : NT B F := .bvar i
private abbrev bs {B F : SortContext sig} (i : Variable B S) : ST B F := .bvar i
private abbrev inAt {B F : SortContext sig} (x : NT B F) (P : ST B F) : Formula sig B F :=
  .rel () (.cons x (.cons P .nil))


open Item1IntrinsicSevenChallenger (sentence)
open DiagramColumns (below belowAt)
open DiagramPairing (below_trans below_irrefl below_trichotomy)

variable {p : Binary} {P H : Real M}

def Persistent (p : Binary) (P : Real M) :=
  ∀ x, member x P → ∃ y, member y P ∧ Rel p y x

def Bad (p : Binary) (x : Num M) : Prop :=
  ∃ P : Real M, member x P ∧ Persistent p P

private def badAt (p : Binary) : OpenFormula sig [N] :=
  .existsE S <| .conj (inAt (fn .here) (bs .here)) <|
    .forallE N <| .imp (inAt (bn .here) (bs (.there .here))) <|
      .existsE N <| .conj (inAt (bn .here) (bs (.there (.there .here))))
        (at₂ p (bn .here) (bn (.there .here)))

theorem badSet (hM : Theory.Models M Z2) (p : Binary) :
    ∃ B : Real M, ∀ x, member x B ↔ Bad p x := by
  obtain ⟨B,h⟩ := DiagramColumns.comprehension_read (badAt p)
    (hM _ (.comprehension _)) (Env.empty (M := M))
  refine ⟨B,fun x => (h x).trans ?_⟩
  simp only [badAt,inAt,Formula.satisfies,at₂_read]
  rfl

theorem Bad.next {x : Num M} (b : Bad p x) : ∃ y, Bad p y ∧ Rel p y x := by
  obtain ⟨P,h,d⟩ := b
  obtain ⟨y,k,l⟩ := d _ h
  exact ⟨y,⟨P,k,d⟩,l⟩

theorem Bad.up {x y : Num M} (b : Bad p y) (hM : Theory.Models M Z2)
    (l : Rel p y x) : Bad p x := by
  obtain ⟨P,h,d⟩ := b
  let add : OpenFormula sig [N,N,S] :=
    .disj (inAt (fn .here) (fs (.there (.there .here)))) (.equal (fn .here) (fn (.there .here)))
  obtain ⟨U,u⟩ := DiagramColumns.comprehension_read add (hM _ (.comprehension _))
    (((Env.empty (M := M)).pushFree P).pushFree x)
  have e (z) : member z U ↔ member z P ∨ z = x := u z
  refine ⟨U,(e _).mpr (Or.inr rfl),?_⟩
  intro z hz
  rcases (e z).mp hz with k|rfl
  · obtain ⟨w,hw,r⟩ := d _ k
    exact ⟨w,(e _).mpr (Or.inl hw),r⟩
  exact ⟨y,(e _).mpr (Or.inl h),l⟩

theorem bad_iff (hM : Theory.Models M Z2) (p : Binary) (x : Num M) :
    Bad p x ↔ ∃ y, Bad p y ∧ Rel p y x :=
  ⟨Bad.next,fun ⟨_,b,l⟩ => b.up hM l⟩

theorem minimum_cut (hM : Theory.Models M Z2) (p : Binary) :
    (sentence p).TrueIn M ↔ ∀ x : Num M, ¬Bad p x := by
  rw [minimum_iff hM]
  constructor
  · rintro no x ⟨P,h,d⟩
    obtain ⟨H,b,_⟩ := descend hM p P ⟨_,h⟩ d
    exact no H b
  intro no H b
  obtain ⟨P,e⟩ := rangeSet hM H
  obtain ⟨x,h,_⟩ := b.1 (zero M)
  refine no x ⟨P,(e _).mpr ⟨_,h⟩,?_⟩
  intro y hy
  obtain ⟨i,k⟩ := (e _).mp hy
  obtain ⟨z,v,_⟩ := b.1 (succ i)
  exact ⟨z,(e z).mpr ⟨_,v⟩,b.2 _ _ _ k v⟩

def Growing (M : Structure.{0,0,0,0} sig) (p : Binary) :=
  ∀ y x : Num M, Rel p y x → below x y

private def notBehind : OpenFormula sig [N,S] :=
  .forallE N <| .imp (columnAt (fs (.there .here)) (fn .here) (bn .here))
    (.neg (belowAt (bn .here) (fn .here)))

theorem Branch.index (b : Branch p H) (hM : Theory.Models M Z2) (g : Growing M p) :
    ∀ i x, column H i x → ¬ below x i := by
  refine DiagramColumns.inductionOnFormula hM notBehind ((Env.empty (M := M)).pushFree H)
    (fun i => ∀ x, column H i x → ¬ below x i) ?_ ?_ ?_
  · intro i
    simp only [notBehind,Formula.satisfies,DiagramColumns.column_read,DiagramColumns.below_read]
    rfl
  · exact fun x _ => DiagramColumns.below_zero hM x
  intro i ih y hy l
  obtain ⟨x,hx,_⟩ := b.1 i
  have lt := g _ _ (b.2 _ _ _ hx hy)
  rcases (DiagramColumns.below_succ hM _ _).mp l with l|e
  · exact ih x hx (below_trans hM lt l)
  rw [e] at lt
  exact ih x hx lt

theorem Branch.cofinal (b : Branch p H) (hM : Theory.Models M Z2) (g : Growing M p)
    (k : Num M) : ∃ i x, column H i x ∧ below k x := by
  obtain ⟨y,hy,_⟩ := b.1 (succ k)
  refine ⟨_,y,hy,?_⟩
  rcases below_trichotomy hM k y with l|e|l
  · exact l
  · exact (b.index hM g _ _ hy ((DiagramColumns.below_succ hM ..).mpr (.inr e.symm))).elim
  exact (b.index hM g _ _ hy ((DiagramColumns.below_succ hM ..).mpr (.inl l))).elim

#print axioms badSet
#print axioms bad_iff
#print axioms minimum_cut
#print axioms Branch.cofinal

private def tailAt : OpenFormula sig [N,N,S] :=
  .conj (inAt (fn .here) (fs (.there (.there .here))))
    (belowAt (fn (.there .here)) (fn .here))

theorem cutTail (hM : Theory.Models M Z2) (P : Real M) (k : Num M) :
    ∃ Q : Real M, ∀ x, member x Q ↔ member x P ∧ below k x := by
  obtain ⟨Q,h⟩ := DiagramColumns.comprehension_read tailAt (hM _ (.comprehension _))
    (((Env.empty (M := M)).pushFree P).pushFree k)
  refine ⟨Q,fun x => (h x).trans ?_⟩
  simp only [tailAt,Formula.satisfies,DiagramColumns.below_read,inAt]
  rfl

theorem Persistent.beyond (u : Persistent p P) (hM : Theory.Models M Z2)
    (g : Growing M p) (inh : ∃ x, member x P) (k : Num M) :
    ∃ H : Real M, Branch p H ∧ ∀ i x, column H i x → member x P ∧ below k x := by
  obtain ⟨L,l,st⟩ := descend hM _ _ inh u
  obtain ⟨i,x,v,w⟩ := l.cofinal hM g k
  obtain ⟨Q,e⟩ := cutTail hM P k
  have persist : Persistent p Q := by
    intro z hz
    obtain ⟨zp,lz⟩ := (e z).mp hz
    obtain ⟨y,yp,yz⟩ := u _ zp
    exact ⟨y,(e _).mpr ⟨yp,below_trans hM lz (g _ _ yz)⟩,yz⟩
  obtain ⟨H,b,a⟩ := descend hM p Q ⟨x,(e x).mpr ⟨st _ _ v,w⟩⟩ persist
  exact ⟨H,b,fun j y h => (e y).mp (a j y h)⟩

def Infinite (x : Num M) : Prop := ∀ n, below (FormalEndpoint.number M n) x

theorem infinite_of_nonstandard (hM : Theory.Models M Z2) (ns : ¬StandardNumbers M) :
    ∃ k : Num M, Infinite k := by
  unfold StandardNumbers Function.Surjective at ns
  push Not at ns
  obtain ⟨k,nk⟩ := ns
  refine ⟨k,fun n => ?_⟩
  rcases below_trichotomy hM (FormalEndpoint.number M n) k with l|e|r
  · exact l
  · exact (nk n e).elim
  exfalso
  induction n with
  | zero => exact DiagramColumns.below_zero hM k r
  | succ n ih =>
    rcases (DiagramColumns.below_succ hM ..).mp r with l|eq
    · exact ih l
    exact nk n eq.symm

theorem onlyInfinite (hM : Theory.Models M Z2) (ns : ¬StandardNumbers M) (g : Growing M p) :
    (sentence p).TrueIn M ↔
      ∀ H : Real M, Branch p H → ¬(∀ i x, column H i x → Infinite x) := by
  constructor
  · exact fun h H b => ((minimum_iff hM p).mp h H b).elim
  intro no
  apply (minimum_cut hM p).mpr
  rintro x ⟨P,h,d⟩
  obtain ⟨k,u⟩ := infinite_of_nonstandard hM ns
  obtain ⟨H,b,a⟩ := d.beyond hM g ⟨x,h⟩ k
  exact no H b (fun i y v n => below_trans hM (u n) (a i y v).2)

#print axioms Persistent.beyond
#print axioms onlyInfinite
end IHMS2.Internal
