import IHMS2Bounds.VectorLadder
namespace IHMS2.Level
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

variable {P : Matrix → Prop} {e f : Matrix → Matrix}

def Later (P : Matrix → Prop) (e : Matrix → Matrix) (A T : Matrix) :=
  P T ∧ ∀ B, earlier B A → MatLT (e B) T

structure Lists (e : Matrix → Matrix) (P : Matrix → Prop) : Prop where
  std : ∀ A, P A → Std A
  atIndex : ∀ A, Std A → Later P e A (e A)
  least : ∀ A, Std A → ∀ T, Later P e A T → ¬MatLT T (e A)

noncomputable def listBy (P : Matrix → Prop) : Matrix → Matrix :=
  orderWF.fix (C:=fun _ => Matrix) (fun A g =>
    chooseLeast (fun T => P T ∧ ∀ B, ∀ h : earlier B A, MatLT (g B h) T))

theorem listBySpec (std : ∀ A, P A → Std A) (inP : ∀ A, Std A → P (f A))
    (ord : ∀ A B, Std A → Std B → MatLT A B → MatLT (f A) (f B)) :
    Lists (listBy P) P := by
  have s (A) (a : Std A) : Later P (listBy P) A (listBy P A) ∧
      (∀ T, Later P (listBy P) A T → ¬MatLT T (listBy P A)) ∧
        ¬MatLT (f A) (listBy P A) := by
    induction A using orderWF.induction with
    | h A ih =>
      have r : Later P (listBy P) A (f A) := by
        refine ⟨inP _ a,?_⟩
        intro B b
        have z := (ih B b b.1).2.2
        rcases (matTri _ _).resolve_left z with eq|l
        · rw [← eq];exact ord _ _ b.1 a b.2
        exact matTrans l (ord _ _ b.1 a b.2)
      have eq : listBy P A = chooseLeast (Later P (listBy P) A) := by
        conv => lhs;rw [listBy,WellFounded.fix_eq]
        rfl
      have spec := chosenLeast (P:=Later P (listBy P) A) (fun _ t => std _ t.1) ⟨_,r⟩
      rw [← eq] at spec
      exact ⟨spec.1,spec.2,spec.2 _ r⟩
  exact ⟨std,fun A a => (s A a).1,fun A a => (s A a).2.1⟩

theorem Lists.inSet (r : Lists e P) (a : Std A) : P (e A) :=
  (r.atIndex _ a).1

theorem Lists.image (r : Lists e P) (a : Std A) : Std (e A) :=
  r.std _ (r.inSet a)

theorem Lists.up (r : Lists e P) (a : Std A) (b : Std B) (l : MatLT A B) :
    MatLT (e A) (e B) := (r.atIndex _ b).2 _ ⟨a,l⟩

theorem Lists.sign (r : Lists e P) (a : Std A) (b : Std B) :
    MatLT (e A) (e B) ↔ MatLT A B := by
  refine ⟨fun l => ?_,r.up a b⟩
  rcases matTri A B with m|rfl|m
  · exact m
  · exact False.elim (matIrrefl l)
  exact False.elim (matAsym l (r.up b a m))

theorem Lists.above (r : Lists e P) (a : Std A) : ¬MatLT (e A) A := by
  induction A using orderWF.induction with
  | h A ih =>
    intro l
    have g := r.image a
    exact ih _ ⟨g,l⟩ g (r.up g a l)

theorem Lists.onto (r : Lists e P) (b : P B) : ∃ A, Std A ∧ e A = B := by
  obtain ⟨A,⟨a,h⟩,v⟩ := minStd (P:=fun X => Std X ∧ ¬ MatLT (e X) B)
    (fun _ m => m.1) ⟨B,r.std _ b,r.above (r.std _ b)⟩
  have z : Later P e A B := ⟨b,fun C c =>
    Classical.byContradiction (fun l => v C ⟨c.1,l⟩ c.2)⟩
  exact ⟨A,a,((matTri _ _).resolve_left h).resolve_right (r.least _ a _ z)⟩

theorem Lists.fixed (r : Lists e P) (t : P T)
    (hit : ∀ A, earlier A T → P (f A) ∧ MatLT (f A) T)
    (ord : ∀ A B, earlier A T → earlier B T → MatLT A B → MatLT (f A) (f B)) :
    e T = T := by
  have bd (A) (a : earlier A T) : ¬MatLT (f A) (e A) := by
    induction A using orderWF.induction with
    | h A ih =>
      refine r.least _ a.1 _ ⟨(hit _ a).1,?_⟩
      intro B b
      have v : earlier B T := ⟨b.1,matTrans b.2 a.2⟩
      rcases (matTri _ _).resolve_left (ih _ b v) with u|u
      · rw [← u];exact ord _ _ v a b.2
      exact matTrans u (ord _ _ v a b.2)
  have q := r.std _ t
  apply ((matTri _ _).resolve_left (r.above q)).resolve_right
  refine r.least _ q _ ⟨t,?_⟩
  intro A a
  rcases (matTri _ _).resolve_left (bd _ a) with u|u
  · rw [← u];exact (hit _ a).2
  exact matTrans u (hit _ a).2

theorem trees : Lists enumerate Tree :=
  ⟨fun _ t => t.std,fun _ a => (enumSpec a).1,fun _ a => (enumSpec a).2.1⟩

#print axioms listBySpec
#print axioms Lists.fixed
#print axioms Lists.onto
end IHMS2.Level
