import IHMS2Bounds.DiagonalLimit
namespace IHMS2.Diagonal
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc Sill
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}
variable {P Q : Matrix → Prop} {f : Matrix → Matrix}

def Interior (V : Matrix) (t : Nat) (T : Matrix) :=
  Wide V 2 T ∧ V ++ [liftRow t zero] <+: T

def RegionAt (V : Matrix) (t : Nat) (T : Matrix) :=
  Wide V 2 T ∧ (T = apex V t ∨ V ++ [liftRow t zero] <+: T)

theorem initial (V) (l : 2 ≤ t) : RegionAt V t (apex V t) := by
  refine ⟨⟨List.prefix_append _ _,?_⟩,.inl rfl⟩
  intro i q u
  rw [apexLen] at u
  obtain rfl : i = V.length := by omega
  rw [apexTip];exact l

theorem RegionAt.bound (r : RegionAt V t (apex W b)) : V.length ≤ W.length ∧ 2 ≤ b := by
  have p : V.length ≤ W.length := by
    rcases r.2 with e|e
    · have k := congrArg List.length e
      simp only [apexLen] at k;omega
    have k := e.length_le
    simp at k;omega
  obtain d := r.1.2 _ p (by rw [apexLen];omega)
  rw [apexTip] at d
  exact ⟨p,d⟩

theorem RegionAt.extend (r : RegionAt V t (apex W b)) (a : Std A) (ne : A ≠ []) :
    Interior V t (graft W b A) := by
  obtain ⟨p,q⟩ := r.bound
  have h := r.1.pre p (List.prefix_append W [tip b])
  refine ⟨⟨h.1.trans (List.prefix_append _ _),?_⟩,?_⟩
  · intro i l w
    rcases Nat.lt_or_ge i W.length with d|d
    · rw [graft,preRows d];exact h.2 i l d
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le d
    rw [graft,List.length_append,liftLen] at w
    rw [slotCell _ _ (by omega)]
    exact Nat.le_trans q (Nat.le_add_left _ _)
  rcases r.2 with e|e
  · have u := congrArg List.length e
    simp only [apexLen] at u
    obtain ⟨rfl,w⟩ := List.append_inj e (Nat.succ.inj u)
    have y := congrFun (List.singleton_inj.mp w) 0
    change b = t at y
    subst b
    obtain ⟨c,L,rfl⟩ := List.exists_cons_of_ne_nil ne
    have x : c = zero := funext (starts a.domain.1)
    subst c
    exact ⟨liftWord t L,by simp [graft,liftWord]⟩
  have z : V.length < W.length := by
    apply Nat.lt_of_le_of_ne p
    intro h
    have j := e.eq_of_length (by simp [h])
    have k := (List.append_inj j h).2
    have y := congrFun (List.singleton_inj.mp k) 1
    exact absurd y (by decide : ¬(0:Nat) = 1)
  exact (List.prefix_of_prefix_length_le e (List.prefix_append W [tip b])
    (by simp;omega)).trans (List.prefix_append _ _)

theorem RegionAt.step (r : RegionAt V t T) (c : Child T U) : RegionAt V t U := by
  obtain ⟨W,b,L,_,rfl,a,ne,rfl⟩ := c
  have h := r.extend a ne
  exact ⟨h.1,.inr h.2⟩

theorem RegionAt.tail (r : RegionAt V t (apex W b)) (g : Ground W b)
    (a : earlier A (apex W b)) :
    ∃ D, Interior V t D ∧ Tree D ∧ Std (D ++ [liftRow 2 zero]) ∧
      MatLT A D ∧ MatLT (D ++ [liftRow 2 zero]) (apex W b) := by
  have len : 1 < (apex W b).length := by rw [apexLen];have := g.pos;omega
  have u := r.extend (addZero a.1) (by simp)
  obtain ⟨q,y,w⟩ := groundGraft g (addZero a.1) (addBelow (groundTree g) len a.2)
  have h := wideExists (groundTree g).std r.1 (by decide) q.std u.1 w
  refine ⟨_,u,q,h,matTrans (Forest.extend A [zero] (by simp)) y,?_⟩
  apply Public.appendLess w
  simp [graft]

#print axioms RegionAt.step
#print axioms RegionAt.tail
end IHMS2.Diagonal
