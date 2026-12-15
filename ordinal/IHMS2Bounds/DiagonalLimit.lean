import IHMS2Bounds.DiagonalBase
namespace IHMS2.Diagonal
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc Sill
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}
variable {P Q : Matrix → Prop} {f : Matrix → Matrix}

structure Family (P : Matrix → Prop) : Prop where
  tree : ∀ {T}, P T → Tree T
  lists : ∀ {A}, Std A → Lists (level P A) (Domain P A)

theorem Supply.family (s : Supply P) : Family P :=
  ⟨s.tree,fun a => (stages s a).1⟩

theorem Family.domainBound (s : Family P) (a : Std A) (d : Domain P A T) : ¬MatLT T A := by
  induction A using orderWF.induction generalizing T with
  | h A ih =>
    intro l
    have y := s.tree d.1
    have e := d.2 _ ⟨y.std,l⟩
    have u := (s.lists y.std)
    obtain ⟨c,L,k⟩ := List.exists_cons_of_ne_nil y.ne
    have q := u.up .zero y.std (by rw [k];exact .shorter)
    rw [e] at q
    exact ih T ⟨y.std,l⟩ y.std (u.inSet .zero) q

theorem domainBound (s : Supply P) (a : Std A) (d : Domain P A T) : ¬MatLT T A :=
  s.family.domainBound a d

theorem Family.diagonalIff (s : Family P) (a : Std A) : Strong P A ↔ level P A [] = A := by
  have e := (s.lists a)
  constructor
  · intro t
    exact ((matTri _ _).resolve_left (s.domainBound a (e.inSet .zero))).resolve_right
      (e.least _ .zero _ ⟨t,by intro _ m;cases m.2⟩)
  intro t
  have f := e.inSet .zero
  rw [t] at f;exact f

theorem diagonalIff (s : Supply P) (a : Std A) : Strong P A ↔ level P A [] = A :=
  s.family.diagonalIff a

theorem both {R : Matrix → Prop}
    (h : ∀ A, earlier A T → ∃ U, R U ∧ MatLT A U ∧ MatLT U T)
    (a : earlier A T) (b : earlier B T) :
    ∃ U, R U ∧ MatLT A U ∧ MatLT B U ∧ MatLT U T := by
  rcases matTri A B with g|rfl|g
  · obtain ⟨U,r,m,l⟩ := h _ b
    exact ⟨U,r,matTrans g m,m,l⟩
  · obtain ⟨U,r,m,l⟩ := h _ a
    exact ⟨U,r,m,m,l⟩
  obtain ⟨U,r,m,l⟩ := h _ a
  exact ⟨U,r,m,matTrans g m,l⟩

theorem Family.strongClosed (s : Family P) (c : Closed P) : Closed (Strong P) := by
  intro T t h
  have p : P T := by
    apply c t;intro A a
    obtain ⟨U,r,m,l⟩ := h _ a
    exact ⟨U,r.1,m,l⟩
  refine ⟨p,?_⟩
  intro A a
  induction A using orderWF.induction with
  | h A ih =>
    refine closedAt (s.lists a.1) ⟨p,fun _ d => ih _ d ⟨d.1,matTrans d.2 a.2⟩⟩ ?_
    intro B b
    obtain ⟨U,r,k,m,l⟩ := both h a b
    exact ⟨U,(s.tree r.1).std,m,l,r.2 _ ⟨a.1,k⟩⟩

theorem strongClosed (s : Supply P) (c : Closed P) : Closed (Strong P) :=
  s.family.strongClosed c

theorem baseLevel (P) : level P [] = listBy P := by
  have e : Domain P [] = P := by
    funext T;apply propext
    exact ⟨And.left,fun u => ⟨u,by intro _ b;cases b.2⟩⟩
  rw [levelEq,e]

theorem Family.baseLists (s : Family P) : Lists (listBy P) P := by
  have e : Domain P [] = P := by
    funext T;apply propext
    exact ⟨And.left,fun u => ⟨u,by intro _ b;cases b.2⟩⟩
  have r := (s.lists .zero)
  rwa [baseLevel,e] at r

theorem baseLists (s : Supply P) : Lists (listBy P) P :=
  s.family.baseLists

theorem atTrees (a : Std A) : level Tree A = varphi A := by
  induction A using orderWF.induction with
  | h A ih =>
    rw [levelEq,varphi,seriesEq,codesAll a]
    apply congrArg listBy
    funext T;apply propext
    constructor
    · rintro ⟨t,h⟩
      refine ⟨t,fun B b => ?_⟩
      rw [← ih B b b.1];exact h _ b
    rintro ⟨t,h⟩
    refine ⟨t,fun B b => ?_⟩
    rw [ih B b b.1];exact h _ b

theorem firstStrong : Strong Tree = Critical := by
  funext T
  apply propext
  exact ⟨fun u => ⟨u.1,fun A a => (atTrees a.1) ▸ u.2 A a⟩,
    fun u => ⟨u.1,fun A a => (atTrees a.1).symm ▸ u.2 A a⟩⟩

#print axioms diagonalIff
#print axioms strongClosed
#print axioms firstStrong
end IHMS2.Diagonal
