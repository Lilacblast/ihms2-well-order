import IHMS2Bounds.SpireTransfer
namespace IHMS2.Spire
open Columns Copies Spine Certificate Routes Forest Crown
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

theorem Hinge.cap (v : Hinge V t) (a : Std A) (lt : MatLT A (apex V t)) :
    ∃ B, Std B ∧ A.length < B.length ∧ Std (graft V t B) ∧ MatLT A B := by
  let k := A.length
  have s := v.fs k
  refine ⟨tower V t (k+1),.move v.top s,?_,.move v.top (v.fs (k+1)),
    s.beyond a lt v.top.domain.1 (stdBounded v.top) (apexLimit V t) (Nat.le_refl _)⟩
  rw [towerSize]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (k+1) v.pos)

theorem Slot.cap (v : Slot V t) (a : Std A) (lt : MatLT A (apex V t)) :
    ∃ B, Std B ∧ A.length < B.length ∧ Std (graft V t B) ∧ MatLT A B :=
  v.hinge.cap a lt

theorem sameFirst (a : Std A) (b : Std B) (u : A ≠ []) (w : A.length < B.length) (V t) :
    SameUntil (rows (graft V t A)) (rows (graft V t B)) (V.length+1) := by
  intro i l j
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with r|rfl
  · rw [graft,graft,preRows r,preRows r]
  have n := List.length_pos_iff.mpr u
  simpa only [Nat.add_zero] using ((slotCell V t n j).trans
    (Eq.trans (congrArg (· + inc t j)
      ((starts a.domain.1 j).trans (starts b.domain.1 j).symm))
      (slotCell V t (Nat.lt_trans n w) j).symm))

theorem Hinge.standard (v : Hinge V t) (a : Std A) (lt : MatLT A (apex V t)) :
    Std (graft V t A) := by
  by_cases n : A = []
  · subst A;exact .move v.top (v.fs 0)
  obtain ⟨B,b,w,j,u⟩ := v.cap a lt
  let X := graft V t A
  let P R := Std R ∧ ¬MatLT R X
  have f : P (graft V t B) := ⟨j,matAsym ((graftSign _ _ _ _).mpr u)⟩
  obtain ⟨R,⟨g,z⟩,m⟩ := minStd (P:=P) (fun _ e => e.1) ⟨_,f⟩
  rcases (matTri _ _).resolve_left z with eq|rise
  · change Std X;rw [← eq];exact g
  obtain ⟨p,C,len,s⟩ := splitUpper rise g 0
  have q := g.domain.1 p (by omega)
  have bad (k D) (d : Next (rows R) p k D) : MatLT D X := by
    apply Classical.byContradiction;intro y
    apply m D ⟨.move g (.expand len d),y⟩
    have e := d.less q
    rwa [colsOfLength len] at e
  have c := bad 0 _ s
  rw [eraseLast s] at c
  obtain ⟨h,l,o⟩ := (beforeLast len rise).resolve_left (fun k => k c)
  have greater : V.length < p := by
    apply Nat.lt_of_not_ge;intro le
    have same := sameFirst a b n w V t
    have first : First (rows (graft V t B)) (rows R) p h :=
      ⟨fun i d r => (same i (by omega) r).symm.trans (o.1 i d r),
       fun i d => (same p (by omega) i).symm.trans (o.2.1 i d),
       by rw [← same p (by omega)];exact o.2.2⟩
    have e := firstAt first (a:=(graft V t B).length) (b:=R.length)
      (by rw [graft,List.length_append,liftLen];omega) (by omega)
    rw [rowsCols,rowsCols] at e
    exact m _ f e
  have d := o.2.2
  cases s with
  | pop off => rw [off] at d;omega
  | copy y e r act dad pick =>
    have lo : ¬ (h < y ∨ rows X h p + 1 < rows R h p) :=
      fun r => matAsym (bad 1 _ (.copy y e _ act dad pick)) (keepsDifference l o q act dad pick r)
    have yh : y = h := by
      apply Nat.le_antisymm (Nat.le_of_not_gt (fun k => lo (.inl k)))
      apply Nat.le_of_not_gt;intro i
      have k : rows R h p = 0 := act.2 h i
      omega
    subst y
    have inc : rows R h p = rows X h p + 1 := by omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt greater)
    simp only [X,graft,List.length_append,liftLen] at l
    obtain ⟨k,S,y,b⟩ := alongHinge v a (p:=i) (h:=h) (by omega) (by omega) q
      ⟨o.1.flip,fun _ e => (o.2.1 _ e).symm⟩ inc act.2 lt
    exact False.elim (b (bad k S y))

theorem Slot.standard (v : Slot V t) (a : Std A) (lt : MatLT A (apex V t)) :
    Std (graft V t A) :=
  v.hinge.standard a lt

theorem Slot.below (a : Std A) (V t) : MatLT (graft V t A) (apex V t) := by
  rw [graft,apex,samePre]
  cases A with
  | nil => exact .shorter
  | cons c cs =>
    have x : c = zero := funext (starts a.domain.1)
    subst c
    exact .first ⟨1,by intro j l;obtain rfl : j = 0 := by omega
                       exact Nat.zero_add _,Nat.zero_lt_one⟩

theorem Hinge.single (v : Hinge V t) (a : Std A) (lt : MatLT A (apex V t)) :
    Tree (graft V t A) := by
  refine ⟨v.standard a lt,by simp [graft,List.length_pos_iff.mp v.pos],?_⟩
  intro i b l
  rcases Nat.lt_or_ge i V.length with u|u
  · rw [graft,preRows u];exact v.core _ b u
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
  simp only [graft,List.length_append,liftLen] at l
  rw [slotCell _ _ (by omega)]
  simp only [inc,if_true]
  have := v.depth;omega

theorem Slot.single (v : Slot V t) (a : Std A) (lt : MatLT A (apex V t)) :
    Tree (graft V t A) :=
  v.hinge.single a lt

theorem Base.cap (v : Base V) (a : Std A) (t : MatLT A (peak V)) :
    ∃ B, Std B ∧ A.length < B.length ∧ Std (graft V V.length B) ∧ MatLT A B :=
  v.slot.cap a t

theorem firstCells (a : Std A) (b : Std B) (u : A ≠ []) (w : A.length < B.length) (V) :
    SameUntil (rows (graft V V.length A)) (rows (graft V V.length B)) (V.length+1) :=
  sameFirst a b u w V V.length

theorem Base.standard (v : Base V) (a : Std A) (t : MatLT A (peak V)) :
    Std (graft V V.length A) :=
  v.slot.standard a t

theorem Base.below (a : Std A) (V) : MatLT (graft V V.length A) (peak V) :=
  Slot.below a V V.length

theorem Base.single (v : Base V) (a : Std A) (t : MatLT A (peak V)) :
    Tree (graft V V.length A) :=
  v.slot.single a t

#print axioms Slot.standard
#print axioms Base.standard
#print axioms Base.single
#print axioms Base.below
end IHMS2.Spire
