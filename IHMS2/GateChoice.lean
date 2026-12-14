import IHMS2.GateOrder

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

def FreeAt (M : Rows) (h p : Nat) :=
  ∀ j, j < h → ∀ u, u < p → ¬ Match M j u p

structure Site (M : Rows) (h s p : Nat) : Prop where
  near : Nearest M h s p
  free : FreeAt M h p

abbrev bar (M : Rows) (h s p : Nat) := gate (trace M s) (p-s) h

structure Choice (M : Rows) (h s : Nat) (K : Codes) (r : Nat) : Prop where
  mem : Match M h r s
  base : h = 0 → r = s
  pass : 0 < h → ∀ u, Match M h u s → r ≤ u → u < s → ¬Loses (trace M u) K
  cut : 0 < h → ∀ u, Match M h u s → u < r →
    ∃ v, Match M h v s ∧ u ≤ v ∧ v < r ∧ Loses (trace M v) K

def GoodAt (M : Rows) (p : Nat) :=
  ∀ h s, Site M h s p → ∀ r, Choice M h s (bar M h s p) r → ¬Loses (trace M r) (trace M p)

theorem Match.le (u : Match M h r s) : r ≤ s := pathLimit u.chain.1

theorem Choice.mono (e : Choice M h s A r) (f : Choice M h s B u)
    (l : ¬Loses B A) : r ≤ u := by
  by_cases z : h = 0
  · simp [e.base z,f.base z]
  apply Nat.le_of_not_gt;intro b
  obtain ⟨v,m,t,a,q⟩ := e.cut (by omega) u f.mem b
  exact f.pass (by omega) v m t (Nat.lt_of_lt_of_le a e.mem.le) (q.right l)

theorem Choice.unique (e : Choice M h s A r) (f : Choice M h s A u) : r = u :=
  Nat.le_antisymm (e.mono f (Loses.irrefl _)) (f.mono e (Loses.irrefl _))

theorem Site.legal (u : Site M h s p) (g : Mountain M p) : Mountain (tight M h p) p := by
  apply Classical.byContradiction;intro bad
  obtain ⟨j,x,d⟩ := lowObstacle g u.near bad
  exact u.free j d.low x d.early (Obstacle.profile g u.near d)

theorem Site.below (u : Site M h s p) : Loses (trace M s) (bar M h s p) := by
  have l := u.near.2.1
  apply gateStart _ (by omega)
  rw [Nat.add_sub_of_le (Nat.le_of_lt l)]
  exact ptrLe u.near.1.chain.2.symm

theorem Unchanged.line (o : Unchanged Y M h p) :
    path Y h p = path M h p := by
  apply pathEq
  intro j l t a
  rcases Nat.lt_or_eq_of_le a with b|b
  · exact o.pre _ b _
  subst t; exact o.below _ l

theorem rootList (o : Unchanged Y M h p) (e : dad Y h p = some s)
    (g : Mountain Y p) (u : Nearest M h s p) :
    InR Y h p s r ↔ Match M h r s := by
  have l := u.2.1
  constructor
  · intro m
    have b := m.1.bound (g.canon h) e
    have rp : r < p := by omega
    have a := m.1.2
    rw [o.line] at a
    refine ⟨⟨comparable a u.1.chain.1 b,?_⟩,?_⟩
    · rw [← o.pre.dadEq rp,← o.pre.dadEq l,m.1.1]
    intro j v;rw [← o.pre _ rp,← o.pre _ l,m.2 j v]
  intro m
  have b := m.le
  have rp : r < p := by omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [o.pre.dadEq rp,o.pre.dadEq l,m.chain.2]
  · rw [o.line];exact (m.join u.1).chain.1
  intro j v;rw [o.pre _ rp,o.pre _ l,m.tail j v]

theorem traceCap (o : Unchanged Y M h p) (e : dad Y h p = some s)
    (top : ∀ j, h < j → Y j p = 0) :
    Twin (trace Y s) (bar M h s p) (p-s+1) := by
  have l := (dadPath e).2
  intro i m j
  unfold bar
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ m) with t|t
  · rw [← (gateBefore _ _ _).cell (.inl t)]
    exact traceEq o.pre (by omega) _
  subst i
  have pos : p-s ≠ 0 := by omega
  rcases Nat.lt_trichotomy j h with a|a|a
  · rw [← (gateBefore _ _ _).cell (.inr ⟨rfl,a⟩)]
    have f : dad Y j p = dad M j p := by
      unfold dad;rw [pathEq (R:=Y) (S:=M) (by
        intro k v x b
        rcases Nat.lt_or_eq_of_le b with lt|eq
        · exact o.pre _ lt _
        subst x;exact o.below _ (by omega))]
    simp [trace,Nat.add_sub_of_le (Nat.le_of_lt l),ptr,f]
  · subst j;rw [gateAt];simp [trace,pos,Nat.add_sub_of_le (Nat.le_of_lt l),ptr,e,indexOf,edge]
  rw [gateLater (show BeforeCell (p-s) h (p-s) j from .inr ⟨rfl,a⟩)]
  simp [trace,pos,Nat.add_sub_of_le (Nat.le_of_lt l),ptr,dadWhenZero (top _ a),indexOf,edge]

theorem smallIff (o : Unchanged Y M h p) (e : dad Y h p = some s)
    (top : ∀ j, h < j → Y j p = 0) (g : Mountain Y p)
    (m : InR Y h p s r) (l : r < s) :
    small Y h p s r ↔ Loses (trace M r) (bar M h s p) := by
  have sp := (dadPath e).2
  have a : Twin (trace Y r) (trace M r) (p-s+1) :=
    fun _ fit => traceEq o.pre (by omega)
  have b := traceCap o e top
  rw [smallTrace g e m l]
  exact ⟨fun low => (low.switch a b).whole,fun low => (gateLoss low).switch a.flip b.flip⟩

theorem excludedSource {f : Nat → Prop} {xs : List Nat} (l : u < excluded f xs) :
    ∃ v, v ∈ xs ∧ u ≤ v ∧ f v ∧ excluded f xs = v+1 := by
  induction xs with
  | nil => simp [excluded] at l
  | cons v xs ih =>
    rw [excluded] at l ⊢
    by_cases b : f v
    · rw [if_pos b] at l ⊢
      exact ⟨v,List.mem_cons_self,by omega,b,rfl⟩
    rw [if_neg b] at l ⊢
    obtain ⟨t,m,a,q,z⟩ := ih l
    exact ⟨t,List.mem_cons_of_mem _ m,a,q,z⟩

theorem isChoice (g : Mountain Y p) (e : dad Y h p = some s)
    (o : Unchanged Y M h p) (top : ∀ j, h < j → Y j p = 0)
    (u : Nearest M h s p) (pick : IsPicked Y h p r) :
    Choice M h s (bar M h s p) r := by
  have m := pickIn e pick
  have mem : ∀ z, InR Y h p s z ↔ Match M h z s := fun _ => rootList o e g u
  refine ⟨(mem r).mp m,?_,?_,?_⟩
  · intro z;subst h;exact zeroPick (g.canon _) e pick
  · obtain ⟨a,xs,ax,arr,rfl⟩ := pick
    obtain rfl : a = s := Option.some.inj (ax.symm.trans e)
    have ord := physicalOrdered Y h p a
    rw [arr] at ord
    intro _ v n b l t
    have inside := (mem v).mpr n
    exact Nat.not_lt_of_ge b ((selectedSpec ord).2 v (by rw [← arr];exact physicalMem.mpr inside)
      ((smallIff o e top g inside l).mpr t))
  obtain ⟨a,xs,ax,arr,rfl⟩ := pick
  obtain rfl : a = s := Option.some.inj (ax.symm.trans e)
  have ord := physicalOrdered Y h p a
  rw [arr] at ord
  intro pos v n l
  have list (z) : z ∈ a::xs ↔ InR Y h p a z := by rw [← arr,physicalMem]
  obtain ⟨start,bound,first⟩ := initialSpec (Y:=Y) (p:=p) (h:=h) ord
  have biasEq : initial Y h p a xs = selected Y h p a xs := by
    obtain ⟨_,le,same⟩ := biased Y (initial Y h p a xs) (a::xs)
    exact Nat.le_antisymm le (Nat.le_of_not_gt fun strict =>
      Nat.ne_of_lt (depthDistinct pos ((list _).mp start).1 m.1 strict) (same 0))
  rw [← biasEq] at l
  have z := Nat.lt_of_not_ge (fun t =>
    Nat.not_le_of_gt l (first _ ((list _).mpr ((mem v).mpr n)) t))
  obtain ⟨b,mb,le,low,cut⟩ := excludedSource z
  have root := (list _).mp mb
  have lt : b < a := by
    refine Nat.lt_of_le_of_ne (root.1.bound (g.canon h) e) ?_
    intro eq;subst b;exact matIrrefl low
  exact ⟨b,(mem _).mp root,le,by rw [← biasEq];omega,(smallIff o e top g root lt).mp low⟩

#print axioms isChoice
#print axioms smallIff
#print axioms Choice.unique
end IHMS2.Copies
