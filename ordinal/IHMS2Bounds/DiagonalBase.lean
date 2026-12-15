import IHMS2Bounds.SmallCritical
namespace IHMS2.Diagonal
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc Sill
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}
variable {P Q : Matrix → Prop} {f : Matrix → Matrix}

def Closed (P : Matrix → Prop) :=
  ∀ {T}, Tree T → (∀ A, earlier A T → ∃ U, P U ∧ MatLT A U ∧ MatLT U T) → P T

def Stable (P : Matrix → Prop) (T : Matrix) :=
  ∃ R : Matrix → Prop, R T ∧ (∀ T U, R T → Child T U → R U) ∧
    ∀ {T Z}, R T → Linked Z T → P T

theorem Stable.step (v : Stable P T) (l : Child T U) : Stable P U := by
  obtain ⟨R,r,d,h⟩ := v
  exact ⟨R,d _ _ r l,d,h⟩

theorem Stable.here (v : Stable P T) (j : Linked Z T) : P T := by
  obtain ⟨_,r,_,h⟩ := v
  exact h r j

structure Supply (P : Matrix → Prop) : Prop where
  tree : ∀ {A}, P A → Tree A
  high : ∀ A, Std A → ∃ V t, Hinge V (t+1) ∧ 0 < t ∧ MatLT A (apex V (t+1)) ∧
    Stable P (apex V (t+1))

noncomputable def level (P : Matrix → Prop) : Matrix → Matrix → Matrix :=
  orderWF.fix (C:=fun _ => Matrix → Matrix) (fun A e =>
    listBy (fun T => P T ∧ ∀ D, ∀ d : earlier D A, e D d T = T))

def Domain (P : Matrix → Prop) (A T : Matrix) :=
  P T ∧ ∀ D, earlier D A → level P D T = T

def Strong (P : Matrix → Prop) (T : Matrix) := Domain P T T

theorem levelEq (P A) : level P A = listBy (Domain P A) := by
  conv => lhs;rw [level,WellFounded.fix_eq]
  rfl

def Stage (P : Matrix → Prop) (A : Matrix) :=
  Lists (level P A) (Domain P A) ∧
    ∀ {T U Z f}, Quotas T f → earlier A T → Linked Z U → MatLT (f A) Z →
      Stable P U → level P A U = U

theorem localDomain (prior : ∀ D, earlier D A → Stage P D) (g : Quotas T f)
    (a : earlier A T) (j : Linked Z U) (l : ¬MatLT Z (f A)) (v : Stable P U) :
    Domain P A U := by
  refine ⟨v.here j,?_⟩
  intro D d
  have q : earlier D T := ⟨d.1,matTrans d.2 a.2⟩
  have u := g.2 D A q a d.2
  apply (prior D d).2 g q j _ v
  rcases (matTri _ _).resolve_left l with e|e
  · rwa [e]
  exact matTrans u e

theorem localMap (prior : ∀ D, earlier D A → Stage P D) (g : Quotas T f)
    (a : earlier A T) (j : Linked Z U) (l : MatLT (f A) Z) (v : Stable P U) :
    ∃ m, Local (Domain P A) U m := by
  obtain ⟨m,h,k⟩ := descendWith j (g.1 _ a) l
  refine ⟨m,?_,k⟩
  intro D d
  obtain ⟨w,b,c⟩ := h D d
  exact ⟨localDomain prior g a w (fun r => matIrrefl r) (v.step c),b⟩

theorem stages (s : Supply P) (a : Std A) : Stage P A := by
  induction A using orderWF.induction with
  | h A ih =>
    have r (D) (d : earlier D A) := ih D d d.1
    have e : Lists (level P A) (Domain P A) := by
      rw [levelEq]
      apply localIndex (fun _ v => (s.tree v.1).std)
      intro B b
      obtain ⟨V,t,u,p,y,z,v⟩ : ∃ V t, Hinge V (t+1) ∧ 0 < t ∧
          MatLT A (apex V (t+1)) ∧ MatLT B (apex V (t+1)) ∧ Stable P (apex V (t+1)) := by
        rcases matTri A B with h|rfl|h
        · obtain ⟨V,t,u,p,l,v⟩ := s.high B b
          exact ⟨_,_,u,p,matTrans h l,l,v⟩
        · obtain ⟨V,t,u,p,l,v⟩ := s.high A a
          exact ⟨_,_,u,p,l,l,v⟩
        obtain ⟨V,t,u,p,l,v⟩ := s.high A a
        exact ⟨_,_,u,p,l,matTrans h l,v⟩
      obtain ⟨m,map⟩ := localMap r (notchQuotas u p) ⟨a,y⟩
        (Plain.self ⟨_,_,u,rfl⟩) (notchBelow a _ _) v
      exact ⟨_,m,z,map⟩
    refine ⟨e,?_⟩
    intro T U Z f g b j l v
    obtain ⟨_,m⟩ := localMap r g b j l v
    exact e.fixed (localDomain r g b j (matAsym l) v) m.hit m.up

theorem strongHinge (s : Supply P) (g : Hinge V (t+1)) (p : 0 < t)
    (v : Stable P (apex V (t+1))) : Strong P (apex V (t+1)) :=
  ⟨v.here (Plain.self ⟨_,_,g,rfl⟩),fun _ a => (stages s a.1).2 (notchQuotas g p) a
    (Plain.self ⟨_,_,g,rfl⟩) (notchBelow a.1 _ _) v⟩

#print axioms stages
#print axioms strongHinge
end IHMS2.Diagonal
