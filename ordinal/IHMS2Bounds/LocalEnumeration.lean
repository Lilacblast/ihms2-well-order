import IHMS2Bounds.PairLimit
namespace IHMS2.Ledge
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

variable {P : Matrix → Prop} {e f : Matrix → Matrix}

structure Local (P : Matrix → Prop) (T : Matrix) (f : Matrix → Matrix) : Prop where
  hit : ∀ A, earlier A T → P (f A) ∧ MatLT (f A) T
  up : ∀ A B, earlier A T → earlier B T → MatLT A B → MatLT (f A) (f B)

theorem localIndex (sub : ∀ A, P A → Std A)
    (maps : ∀ A, Std A → ∃ T f, MatLT A T ∧ Local P T f) : Lists (listBy P) P := by
  have s (A) (a : Std A) : Later P (listBy P) A (listBy P A) ∧
      (∀ D, Later P (listBy P) A D → ¬MatLT D (listBy P A)) := by
    obtain ⟨T,f,l,g⟩ := maps A a
    have v (X) (x : earlier X T) : Later P (listBy P) X (listBy P X) ∧
        (∀ D, Later P (listBy P) X D → ¬MatLT D (listBy P X)) ∧
        ¬MatLT (f X) (listBy P X) := by
      induction X using orderWF.induction with
      | h X ih =>
        have r : Later P (listBy P) X (f X) := by
          refine ⟨(g.hit _ x).1,?_⟩
          intro B b
          have w : earlier B T := ⟨b.1,matTrans b.2 x.2⟩
          rcases (matTri _ _).resolve_left (ih _ b w).2.2 with eq|u
          · rw [← eq];exact g.up _ _ w x b.2
          exact matTrans u (g.up _ _ w x b.2)
        have eq : listBy P X = chooseLeast (Later P (listBy P) X) := by
          conv => lhs;rw [listBy,WellFounded.fix_eq]
          rfl
        have spec := chosenLeast (P:=Later P (listBy P) X) (fun _ t => sub _ t.1) ⟨_,r⟩
        rw [← eq] at spec
        exact ⟨spec.1,spec.2,spec.2 _ r⟩
    have q := v A ⟨a,l⟩
    exact ⟨q.1,q.2.1⟩
  exact ⟨sub,fun A a => (s A a).1,fun A a => (s A a).2⟩

theorem closedAt (g : Lists e P) (t : P T)
    (above : ∀ A, earlier A T → ∃ B, Std B ∧ MatLT A B ∧ MatLT B T ∧ e B = B) : e T = T := by
  have b := g.std _ t
  apply ((matTri _ _).resolve_left (g.above b)).resolve_right
  refine g.least _ b _ ⟨t,?_⟩
  intro A a
  obtain ⟨B,v,u,l,f⟩ := above _ a
  have q := g.up a.1 v u
  rw [f] at q;exact matTrans q l

#print axioms localIndex
#print axioms closedAt
end IHMS2.Ledge
