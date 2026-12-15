import IHMS2Bounds.BM4Bridge

/- The sole hypothesis of the comparison below is a collection of
   separate order embeddings, one for each natural row bound. -/
namespace IHMS2.BM4Bridge
open Columns Copies Forest Certificate Bashicu
variable {a b c d x y : Matrix} {n m : Nat} {g : Matrix → Matrix}

def Box (P : Matrix → Prop) (n : Nat) (x : Matrix) := P x ∧ Below n x
def Through (x t : Matrix) := Std t ∧ ¬ MatLT x t

structure Maps (P Q : Matrix → Prop) (g : Matrix → Matrix) : Prop where
  target : ∀ x, P x → Q (g x)
  mono : ∀ x y, P x → P y → MatLT x y → MatLT (g x) (g y)

/-- Supplied externally by the fixed-row metamathematical argument. -/
def Layers := ∀ n, ∃ g, Maps (Box Std n) (Term short) g

def Offers (x y : Matrix) := ∃ g, Maps (Through x) (Term short) g ∧ g x = y
def FirstImage (x y : Matrix) := Offers x y ∧ ∀ z, Offers x z → ¬ MatLT z y

theorem self (a : Std x) : Through x x := ⟨a,matIrrefl⟩

theorem throughLT (a : Std x) (e : MatLT x y) : Through y x := ⟨a,matAsym e⟩

theorem narrow (e : ¬ MatLT x y) (u : Through y a) : Through x a := by
  refine ⟨u.1,fun l => ?_⟩
  rcases matTri a y with t|rfl|t
  · exact e (matTrans l t)
  · exact e l
  · exact u.2 t

theorem downRows (a : Std x) (u : Below n x) (t : Through x y) : Below n y := by
  rcases matTri y x with l|rfl|l
  · obtain ⟨i,hi⟩ := shapeOf (Copies.Generated.finite (Public.Standard.generated t.1))
    obtain ⟨j,hj⟩ := shapeOf (Copies.Generated.finite (Public.Standard.generated a))
    have q := Columns.heightBound hi hj l
    have b : j ≤ n := by
      apply Nat.le_of_not_gt
      intro ne
      obtain ⟨v,hv,w⟩ := exactSupport hj ne
      exact Nat.zero_ne_one ((u v hv _ (Nat.le_refl _)).symm.trans w)
    exact fun v hv k nk => hi.2 v hv k (Nat.le_trans q (Nat.le_trans b nk))
  · exact u
  · exact False.elim (t.2 l)

theorem firstExists (layers : Layers) (a : Std x) : ∃ y, FirstImage x y := by
  obtain ⟨n,b⟩ := stdBounded a
  obtain ⟨g,m⟩ := layers n
  have sub (t) (v : Through x t) : Box Std n t := ⟨v.1,downRows a b v⟩
  have cover : Offers x (g x) :=
    ⟨g,⟨fun t h => m.target t (sub _ h),fun p q u v => m.mono p q (sub _ u) (sub _ v)⟩,rfl⟩
  apply minStd (P:=Offers x) _ ⟨_,cover⟩
  rintro _ ⟨f,h,rfl⟩
  exact (h.target _ (self a)).sound.1

theorem firstMono (a : Std x) (b : Std y) (l : MatLT x y)
    (p : FirstImage x c) (q : FirstImage y d) : MatLT c d := by
  obtain ⟨f,v,rfl⟩ := q.1
  have sub := fun t (w : Through x t) => narrow (matAsym l) w
  have e : Offers x (f x) :=
    ⟨f,⟨fun t w => v.target _ (sub t w),fun i j u w => v.mono i j (sub i u) (sub j w)⟩,rfl⟩
  have r := v.mono _ _ (throughLT a l) (self b) l
  rcases matTri c (f x) with t|t|t
  · exact matTrans t r
  · exact t.symm ▸ r
  · exact False.elim (p.2 _ e t)

theorem firstMap (layers : Layers) :
    ∃ f, Maps Std (Term short) f ∧ ∀ x, Std x → FirstImage x (f x) := by
  have all (x : Matrix) : ∃ y, Std x → FirstImage x y := by
    by_cases a : Std x
    · obtain ⟨y,h⟩ := firstExists layers a
      exact ⟨y,fun _ => h⟩
    · exact ⟨[],fun e => False.elim (a e)⟩
  obtain ⟨f,h⟩ := Classical.axiomOfChoice all
  refine ⟨f,⟨?_,fun x y a b l => firstMono a b l (h x a) (h y b)⟩,h⟩
  intro x a
  obtain ⟨g,m,e⟩ := (h x a).1
  rw [← e]
  exact m.target x (self a)

/-- Even on a proper initial segment, a self-embedding cannot move a point down. -/
theorem noLower (a : Std x) (v : Maps (Through x) Std g) : ¬MatLT (g x) x := by
  intro l
  let P := fun y => Through x y ∧ MatLT (g y) y
  obtain ⟨y,⟨h,t⟩,least⟩ := minStd (P:=P) (fun _ w => w.1.1) ⟨x,self a,l⟩
  have u := narrow h.2 (throughLT (v.target _ h) t)
  exact least (g y) ⟨u,v.mono _ _ u h t⟩ t

theorem leastOnto (v : Maps Std (Term short) g) (m : ∀ x, Std x → FirstImage x (g x))
    (b : Term short y) : ∃ x, Std x ∧ g x = y := by
  have sy := b.sound.1
  let P := fun x => Std x ∧ ¬MatLT (g x) y
  have py : P y := ⟨sy,noLower sy
    ⟨fun _ z => (v.target _ z.1).sound.1,fun _ _ a c => v.mono _ _ a.1 c.1⟩⟩
  obtain ⟨x,⟨a,l⟩,least⟩ := minStd (P:=P) (fun _ w => w.1) ⟨y,py⟩
  classical
  let f := fun t => if t = x then y else g t
  have fx : f x = y := if_pos rfl
  have w : Offers x y := by
    refine ⟨f,⟨?_,?_⟩,fx⟩
    · intro t u
      unfold f
      split
      · exact b
      · exact v.target _ u.1
    · intro i j u z lt
      have ne : i ≠ x := fun eq => z.2 (eq ▸ lt)
      change MatLT (if i = x then y else g i) (if j = x then y else g j)
      rw [if_neg ne]
      split
      next eq =>
        subst j
        exact Classical.byContradiction fun no => least _ ⟨u.1,no⟩ lt
      next => exact v.mono _ _ u.1 z.1 lt
  exact ⟨x,a,(matTri (g x) y).resolve_left l |>.resolve_right ((m x a).2 _ w)⟩

theorem rankIso (layers : Layers) :
    ∃ f, Maps Std (Term short) f ∧ (∀ x, Std x → FirstImage x (f x)) ∧
      (∀ y, Term short y → ∃ x, Std x ∧ f x = y) := by
  obtain ⟨f,v,m⟩ := firstMap layers
  exact ⟨f,v,m,fun _ => leastOnto v m⟩

theorem noFixedHeight (layers : Layers) (k : Nat) :
    ∃ h, ¬ ∃ f, Maps (Box (Term short) h) (Box Std k) f := by
  obtain ⟨g,v,_⟩ := firstMap layers
  let t := [zero,ones (k+1)]
  have st : Std t := (Term.top (f:=short) k).sound.1
  have b := (v.target _ st).sound.1
  obtain ⟨h,m⟩ := stdBounded b
  refine ⟨h,?_⟩
  rintro ⟨f,u⟩
  have sub (x) (a : Through t x) : Box (Term short) h (g x) := by
    refine ⟨v.target _ a.1,downRows b m ⟨(v.target _ a.1).sound.1,?_⟩⟩
    intro lt
    rcases matTri x t with l|rfl|l
    · exact matAsym lt (v.mono _ _ a.1 st l)
    · exact matIrrefl lt
    · exact a.2 l
  have mp : Maps (Through t) Std (fun x => f (g x)) :=
    ⟨fun x a => (u.target _ (sub x a)).1,fun x y a b e =>
      u.mono _ _ (sub x a) (sub y b) (v.mono x y a.1 b.1 e)⟩
  have d := u.target _ (sub t (self st))
  exact noLower st mp (topAbove d.1.domain.1 d.2)

#print axioms rankIso
#print axioms noFixedHeight
end IHMS2.BM4Bridge
