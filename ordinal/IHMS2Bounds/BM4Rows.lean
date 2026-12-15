import IHMS2Bounds.BM4Assembly
import IHMS2Bounds.CrownStandard

namespace IHMS2.BM4Bridge
open Columns Copies Forest Certificate Bashicu
variable {n m : Nat} {a b : Matrix} {P Q : Matrix → Prop} {f g : Matrix → Matrix}

abbrev start (n : Nat) : Matrix := [zero,ones (n+1)]
abbrev Lower (a x : Matrix) := Term short x ∧ MatLT x a
abbrev Embeds (P Q : Matrix → Prop) := ∃ f, Maps P Q f

theorem apexB (n) : Term short (start n) := .top n

theorem Maps.reflect (m : Maps P Q f) {x y} (u : P x) (v : P y)
    (l : MatLT (f x) (f y)) : MatLT x y := by
  rcases matTri x y with t|rfl|t
  · exact t
  · exact False.elim (matIrrefl l)
  · exact False.elim (matAsym l (m.mono _ _ v u t))

theorem Maps.inverse (m : Maps P Q f) (onto : ∀ y, Q y → ∃ x, P x ∧ f x = y) :
    Embeds Q P := by
  have ex (y : Matrix) : ∃ x, Q y → P x ∧ f x = y := by
    by_cases q : Q y
    · obtain ⟨x,u,e⟩ := onto _ q
      exact ⟨x,fun _ => ⟨u,e⟩⟩
    · exact ⟨[],fun t => False.elim (q t)⟩
  obtain ⟨g,v⟩ := Classical.axiomOfChoice ex
  refine ⟨g,⟨fun _ h => (v _ h).1,?_⟩⟩
  intro x y u w t
  apply m.reflect (v x u).1 (v y w).1
  rwa [(v x u).2,(v y w).2]

theorem compose {R : Matrix → Prop} (l : Embeds P Q) (r : Embeds Q R) : Embeds P R := by
  obtain ⟨f,v⟩ := l
  obtain ⟨g,w⟩ := r
  exact ⟨g ∘ f,⟨fun x u => w.target _ (v.target x u),
    fun x y u t lt => w.mono _ _ (v.target x u) (v.target y t) (v.mono _ _ u t lt)⟩⟩

theorem lowerComparison (_aB : Term short a) (bB : Term short b) :
    Embeds (Lower a) (Lower b) ↔ ¬ MatLT b a := by
  constructor
  · rintro ⟨g,v⟩ lt
    have sub : Lower a b := ⟨bB,lt⟩
    let D := fun x => Lower a x ∧ MatLT (g x) x
    have ex : D b := ⟨sub,(v.target _ sub).2⟩
    obtain ⟨x,⟨p,d⟩,least⟩ := Bashicu.least (P:=D) (fun _ h => h.1.1) ⟨_,ex⟩
    have q : Lower a (g x) := ⟨(v.target _ p).1,matTrans d p.2⟩
    exact least _ ⟨q,v.mono _ _ q p d⟩ d
  · intro h
    refine ⟨id,⟨?_,fun _ _ _ _ t => t⟩⟩
    rintro x ⟨u,t⟩
    rcases matTri a b with l|rfl|l
    · exact ⟨u,matTrans t l⟩
    · exact ⟨u,t⟩
    · exact False.elim (h l)

theorem rowCut (m : Nat) : Box (Term short) m = Lower (start m) := by
  funext x
  apply propext
  exact ⟨fun h => ⟨h.1,(Crown.rowSegment h.1.sound.1 m).mp h.2⟩,
    fun h => ⟨h.1,(Crown.rowSegment h.1.sound.1 m).mpr h.2⟩⟩

theorem cuts (v : Maps Std (Term short) f) (o : ∀ y, Term short y → ∃ x, Std x ∧ f x = y)
    (n : Nat) :
    Embeds (Box Std n) (Lower (f (start n))) ∧
    Embeds (Lower (f (start n))) (Box Std n) := by
  have sn := (apexB n).sound.1
  have w : Maps (Box Std n) (Lower (f (start n))) f :=
    ⟨fun _ u => ⟨v.target _ u.1,v.mono _ _ u.1 sn ((Crown.rowSegment u.1 n).mp u.2)⟩,
      fun _ _ u t => v.mono _ _ u.1 t.1⟩
  refine ⟨⟨f,w⟩,w.inverse ?_⟩
  rintro y ⟨q,l⟩
  obtain ⟨x,u,rfl⟩ := o _ q
  exact ⟨x,⟨u,(Crown.rowSegment u n).mpr (v.reflect u sn l)⟩,rfl⟩

theorem rowComparison (v : Maps Std (Term short) f)
    (o : ∀ y, Term short y → ∃ x, Std x ∧ f x = y) (n m : Nat) :
    (Embeds (Box Std n) (Box (Term short) m) ↔ ¬ MatLT (start m) (f (start n))) ∧
    (Embeds (Box (Term short) m) (Box Std n) ↔ ¬ MatLT (f (start n)) (start m)) := by
  rw [rowCut]
  obtain ⟨l,r⟩ := cuts v o n
  have b := v.target _ (apexB n).sound.1
  rw [← lowerComparison b (apexB m),← lowerComparison (apexB m) b]
  exact ⟨⟨compose r,compose l⟩,⟨fun w => compose w l,fun w => compose w r⟩⟩

theorem equalRows (v : Maps Std (Term short) f)
    (o : ∀ y, Term short y → ∃ x, Std x ∧ f x = y) (n : Nat) :
    Embeds (Box Std n) (Box (Term short) n) ↔ f (start n) = start n := by
  have sn := (apexB n).sound.1
  have inc : ¬ MatLT (f (start n)) (start n) := noLower (g:=f) sn
    ⟨fun _ h => (v.target _ h.1).sound.1,fun _ _ p q => v.mono _ _ p.1 q.1⟩
  rw [(rowComparison v o n n).1]
  constructor
  · intro t
    exact ((matTri _ _).resolve_left inc).resolve_right t
  · intro e; rw [e]; exact matIrrefl

#print axioms rowComparison
#print axioms equalRows
end IHMS2.BM4Bridge
