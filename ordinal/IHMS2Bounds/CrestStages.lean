import IHMS2Bounds.CrestSupply
namespace IHMS2.Terrace
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc Sill Diagonal
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v u z : Col}
variable {P Q : Matrix → Prop} {f : Matrix → Matrix}

def FixAt (n : Nat) (P : Matrix → Prop) (A : Matrix) :=
  ∀ {T U Z f}, Allows n T f → earlier A T → Combined n Z U → MatLT (f A) Z →
    Preserves n P U → level P A U = U

theorem domainAt (prior : ∀ D, earlier D A → FixAt n P D)
    (g : Allows n T f) (a : earlier A T) (j : Combined n Z U)
    (l : ¬MatLT Z (f A)) (v : Preserves n P U) : Domain P A U := by
  refine ⟨v.here j,?_⟩
  intro D d
  have q : earlier D T := ⟨d.1,matTrans d.2 a.2⟩
  have u := g.2 D A q a d.2
  apply prior D d g q j _ v
  rcases (matTri _ _).resolve_left l with e|e
  · rwa [e]
  exact matTrans u e

theorem embedsAt (prior : ∀ D, earlier D A → FixAt n P D)
    (g : Allows n T f) (a : earlier A T) (j : Combined n Z U)
    (l : MatLT (f A) Z) (v : Preserves n P U) :
    ∃ m, Local (Domain P A) U m := by
  obtain ⟨m,h,k⟩ := descendVector j (g.1 _ a).1 l
  refine ⟨m,?_,k⟩
  intro D d
  obtain ⟨w,b,c⟩ := h D d
  exact ⟨domainAt prior g a w (fun r => matIrrefl r) (v.step c),b⟩

theorem Enough.pair (s : Enough n P) (a : Std A) (b : Std B) :
    ∃ T, MatLT A T ∧ MatLT B T ∧ ReadyAt n T ∧ Preserves n P T := by
  rcases matTri A B with h|rfl|h
  · obtain ⟨T,l,v⟩ := s.high B b
    exact ⟨_,matTrans h l,l,v⟩
  · obtain ⟨T,l,v⟩ := s.high A a
    exact ⟨_,l,l,v⟩
  obtain ⟨T,l,v⟩ := s.high A a
  exact ⟨_,l,matTrans h l,v⟩

theorem Enough.stages (s : Enough n P) (a : Std A) :
    Lists (level P A) (Domain P A) ∧ FixAt n P A := by
  induction A using orderWF.induction with
  | h A ih =>
    have r (D) (d : earlier D A) : FixAt n P D := (ih D d d.1).2
    have e : Lists (level P A) (Domain P A) := by
      rw [levelEq]
      apply localIndex (fun _ v => (s.tree v.1).std)
      intro B b
      obtain ⟨T,y,z,⟨g,f,h⟩,v⟩ := s.pair a b
      have u : earlier A T := ⟨a,y⟩
      obtain ⟨m,map⟩ := embedsAt r h u g.self (h.1 _ u).2 v
      exact ⟨_,m,z,map⟩
    refine ⟨e,?_⟩
    intro T U Z f g b j l v
    obtain ⟨_,m⟩ := embedsAt r g b j l v
    exact e.fixed (domainAt r g b j (matAsym l) v) m.hit m.up

theorem Enough.family (s : Enough n P) : Diagonal.Family P :=
  ⟨s.tree,fun a => (s.stages a).1⟩

theorem readyStrong (s : Enough n P) (g : ReadyAt n T) (v : Preserves n P T) :
    Strong P T := by
  obtain ⟨q,f,r⟩ := g
  exact ⟨v.here q.self,fun _ a => (s.stages a.1).2 r a q.self (r.1 _ a).2 v⟩

#print axioms Enough.stages
#print axioms readyStrong
end IHMS2.Terrace
