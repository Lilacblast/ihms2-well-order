import IHMS2Bounds.MountedIndex
namespace IHMS2.Ridge
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

noncomputable def veb : Matrix → Matrix → Matrix :=
  orderWF.fix (C:=fun _ => Matrix → Matrix) (fun B f =>
    listBy (fun T => Tree T ∧ ∀ X, ∀ h : earlier X B, Index X → f X h T = T))

def Tier (B T : Matrix) :=
  Tree T ∧ ∀ X, earlier X B → Index X → veb X T = T

theorem vebEq (B) : veb B = listBy (Tier B) := by
  conv => lhs;rw [veb,WellFounded.fix_eq]
  rfl

theorem firstTree (x : Tree X) : [zero] <+: X := by
  obtain ⟨c,D,rfl⟩ := List.exists_cons_of_ne_nil x.ne
  have u : c = zero := funext (starts x.std.domain.1)
  subst c;exact ⟨D,rfl⟩

theorem tierIntro (b : Tree T)
    (w : ∀ X, earlier X B → Index X → Tier X T → veb X T = T) :
    Tier B T := by
  refine ⟨b,?_⟩
  intro X e x
  induction X using orderWF.induction with
  | h X ih =>
    exact w X e x ⟨b,fun Y l y => ih Y l ⟨l.1,matTrans l.2 e.2⟩ y⟩

def LevelOK (B : Matrix) :=
  Lists (veb B) (Tier B) ∧ ∀ T, Nest B T → Tier B T

theorem nestStep (y : Index B) (u : ∀ X, earlier X B → Index X → LevelOK X)
    (t : Nest B T) : Tier B T := by
  apply tierIntro t.tree
  intro X e x z
  obtain ⟨V,v,b,std,rfl⟩ := t
  have f := u X e x
  obtain ⟨p,D,l,q⟩ := splitUpper e.2 y.1.std 0
  cases q with
  | pop off =>
    have a := Nat.eq_zero_of_not_pos (fun w => Nat.ne_of_gt
      (y.1.single p w (by omega)) (off 0))
    have eq := (firstTree y.1).eq_of_length (by simp;omega)
    exact False.elim (preNoninc (firstTree x.1) (by rw [eq];exact e.2))
  | copy j s r act d pick =>
    have h : j < 2 := Nat.lt_of_not_ge (fun h => Nat.ne_of_gt act.1 (atRow y.2 (by omega) h))
    rcases Nat.eq_zero_or_pos j with rfl|w
    · have m := lowerMap v y l act std x.1 e.2
      apply f.1.fixed z _ m.up
      intro A a
      obtain ⟨i,k⟩ := m.hit A a
      exact ⟨f.2 _ i,k⟩
    obtain rfl : j = 1 := by omega
    apply closedAt f.1 z
    intro A a
    obtain ⟨Z,U,i,k,n,o,w,l⟩ := upperCofinal v b y l act std x.1 e.2 a
    have b' := (u Z ⟨i.1.std,n⟩ i).2 U o
    exact ⟨U,b'.1.std,w,l,b'.2 X ⟨x.1.std,k⟩ x⟩

theorem railAbove (a : Std A) : MatLT A (rail 2 A) := by
  have hi (X : Matrix) (b : Std X) : ¬MatLT (numbered 3 X) X := by
    induction X using orderWF.induction with
    | h X ih =>
      intro l
      have f := (numberedSpec b 3).1
      exact ih _ ⟨f,l⟩ f (numberedUp 3 l)
  rcases (matTri _ _).resolve_left (hi _ a) with e|e
  · have t := congrArg List.length e
    simp [numbered,Numbered.size] at t
  exact matTrans e (extend _ _ (by simp))

theorem levels (y : Index B) : LevelOK B := by
  induction B using orderWF.induction with
  | h B ih =>
    have h {T} := nestStep (T:=T) y ih
    refine ⟨?_,fun _ => h⟩
    rw [vebEq]
    apply localIndex (fun _ r => r.1.std)
    intro A a
    have m := mountMap y (railSpec a (by decide : 0 < 2))
    refine ⟨_,_,railAbove a,?_,m.up⟩
    intro D d
    obtain ⟨f,l⟩ := m.hit D d
    exact ⟨h f,l⟩

#print axioms nestStep
#print axioms levels
end IHMS2.Ridge
