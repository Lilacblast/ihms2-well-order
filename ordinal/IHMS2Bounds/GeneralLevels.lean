import IHMS2Bounds.PlantedIndex
namespace IHMS2.Arc
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

noncomputable def series : Matrix → Matrix → Matrix :=
  orderWF.fix (C:=fun _ => Matrix → Matrix) (fun B f =>
    listBy (fun T => Tree T ∧ ∀ X, ∀ h : earlier X B, Tree X → f X h T = T))

def ClassAt (B T : Matrix) :=
  Tree T ∧ ∀ X, earlier X B → Tree X → series X T = T

theorem seriesEq (B) : series B = listBy (ClassAt B) := by
  conv => lhs;rw [series,WellFounded.fix_eq]
  rfl

theorem classIntro (b : Tree T)
    (w : ∀ X, earlier X B → Tree X → ClassAt X T → series X T = T) :
    ClassAt B T := by
  refine ⟨b,?_⟩
  intro X e x
  induction X using orderWF.induction with
  | h X ih =>
    exact w X e x ⟨b,fun Y l y => ih Y l ⟨l.1,matTrans l.2 e.2⟩ y⟩

def RangeAt (n : Nat) (B : Matrix) :=
  Lists (series B) (ClassAt B) ∧ ∀ T, Planted n B T → ClassAt B T

theorem Sized.under (y : Sized n B) (x : Tree X) (l : MatLT X B) : Sized n X :=
  ⟨x,(rowSegment x.std (n+1)).mpr (matTrans l ((rowSegment y.1.std (n+1)).mp y.2))⟩

theorem plantStep (dep : 0 < n) (y : Sized n B)
    (u : ∀ X, earlier X B → Sized n X → RangeAt n X)
    (t : Planted n B T) : ClassAt B T := by
  apply classIntro (t.tree dep)
  intro X e x z
  obtain ⟨V,v,b,std,rfl⟩ := t
  have f := u X e (y.under x e.2)
  obtain ⟨p,D,l,q⟩ := splitUpper e.2 y.1.std 0
  cases q with
  | pop off =>
    have a := Nat.eq_zero_of_not_pos (fun w => Nat.ne_of_gt
      (y.1.single p w (by omega)) (off 0))
    have eq := (firstTree y.1).eq_of_length (by simp;omega)
    exact False.elim (preNoninc (firstTree x) (by rw [eq];exact e.2))
  | copy j s r act d pick =>
    have h : j < n+1 := Nat.lt_of_not_ge (fun h => Nat.ne_of_gt act.1 (atRow y.2 (by omega) h))
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with w|rfl
    · have m := lowMap v y l act w std x e.2
      apply f.1.fixed z _ m.up
      intro A a
      obtain ⟨i,k⟩ := m.hit A a
      exact ⟨f.2 _ i,k⟩
    apply closedAt f.1 z
    intro A a
    obtain ⟨Z,U,i,k,r,o,w,l⟩ := stackCofinal dep v b y l act std x e.2 a
    have b' := (u Z ⟨i.1.std,r⟩ i).2 U o
    exact ⟨U,b'.1.std,w,l,b'.2 X ⟨x.std,k⟩ x⟩

theorem numberedLength (n) (A) : (numbered n A).length = A.length+1 := by
  induction n with
  | zero => simp [numbered]
  | succ n ih => rw [numbered,Numbered.size,ih]

theorem railsAbove (n) (a : Std A) : MatLT A (rail n A) := by
  have hi (X : Matrix) (b : Std X) : ¬MatLT (numbered (n+1) X) X := by
    induction X using orderWF.induction with
    | h X ih =>
      intro l
      have f := (numberedSpec b (n+1)).1
      exact ih _ ⟨f,l⟩ f (numberedUp (n+1) l)
  rcases (matTri _ _).resolve_left (hi _ a) with e|e
  · have t := congrArg List.length e
    simp [numberedLength] at t
  exact matTrans e (extend _ _ (by simp))

theorem ranges (dep : 0 < n) (y : Sized n B) : RangeAt n B := by
  induction B using orderWF.induction with
  | h B ih =>
    have h {T} := plantStep (T:=T) dep y ih
    refine ⟨?_,fun _ => h⟩
    rw [seriesEq]
    apply localIndex (fun _ r => r.1.std)
    intro A a
    have m := plantMap y (railSpec a (Nat.succ_pos n))
    refine ⟨_,_,railsAbove _ a,?_,m.up⟩
    intro D d
    obtain ⟨f,l⟩ := m.hit D d
    exact ⟨h f,l⟩

theorem allSeries (y : Tree B) : Lists (series B) (ClassAt B) := by
  obtain ⟨n,f⟩ := stdBounded y.std
  have b : Below (n+1+1) B := fun c m j l => f c m j (by omega)
  exact (ranges (Nat.succ_pos n) ⟨y,b⟩).1

#print axioms plantStep
#print axioms ranges
#print axioms allSeries
end IHMS2.Arc
