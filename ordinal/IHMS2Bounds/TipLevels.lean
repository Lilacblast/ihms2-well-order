import IHMS2Bounds.TipSuccessor
namespace IHMS2.Ledge
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

def notch (V : Matrix) (t : Nat) (A : Matrix) := apex (graft V (t+1) A) t

theorem afterGraft (V t A) : After V t (graft V (t+1) A) := by
  refine ⟨List.prefix_append _ _,?_⟩
  intro i u l
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le u
  simp only [graft,List.length_append,liftLen] at l
  apply High.more
  change t < rows (graft V (t+1) A) 0 (V.length+r)
  rw [slotCell _ _ (by omega)]
  simp [inc];omega

theorem notchUp (V t) (l : MatLT A B) : MatLT (notch V t A) (notch V t B) :=
  (afterGraft V t B).up (List.prefix_append _ _) ((graftSign V (t+1) _ _).mpr l)

theorem notchBelow (a : Std A) (V t) : MatLT (notch V t A) (apex V (t+1)) := by
  rw [notch,apex,graft,apex,List.append_assoc,samePre]
  cases A with
  | nil => exact .first ⟨0,fun _ w => by omega,Nat.lt_succ_self _⟩
  | cons c cs =>
    have x : c = zero := funext (starts a.domain.1)
    subst c
    exact .first ⟨1,by intro j l;obtain rfl : j = 0 := by omega
                       exact Nat.zero_add _,Nat.zero_lt_one⟩

theorem notchHinge (g : Hinge V (t+1)) (pos : 0 < t)
    (a : Std A) (l : MatLT A (apex V (t+1))) : Hinge (graft V (t+1) A) t := by
  have e := afterGraft V t A
  have y := g.single a l
  refine ⟨hingeExists g pos y.std e (Slot.below a V _),
    List.length_pos_iff.mpr y.ne,pos,y.single,?_⟩
  intro i b w z vis
  rcases Nat.lt_or_ge i V.length with m|m
  · rw [graft,preRows m] at z ⊢
    apply g.mid _ b m (by omega)
    intro x u l
    have r := vis x u (by simp [graft];omega)
    rwa [graft,preRows m,preRows l] at r
  exact False.elim (Nat.not_le_of_gt z (e.2 i m w).1)

theorem notchSlot (g : Slot V (t+1)) (pos : 0 < t)
    (a : Std A) (l : MatLT A (apex V (t+1))) : Slot (graft V (t+1) A) t := by
  have e := afterGraft V t A
  have y := g.single a l
  refine ⟨tipExists g pos y.std e (Slot.below a V _),
    List.length_pos_iff.mpr y.ne,pos,y.single,?_⟩
  intro i b w z
  rcases Nat.lt_or_ge i V.length with m|m
  · rw [graft,preRows m] at z ⊢
    exact g.mid _ b m (by omega)
  exact False.elim (Nat.not_le_of_gt z (e.2 i m w).1)

theorem hingeFixed (g : Hinge V t) (l : k < t) : phi k (apex V t) = apex V t := by
  induction k generalizing V t with
  | zero => rw [phi];exact g.fixed.2
  | succ k ih =>
    cases t with
    | zero => omega
    | succ t =>
      have z := phiLists (k+1)
      rw [Family] at z
      apply z.fixed (f:=notch V t) ⟨g.top,ih g (by omega)⟩
      · intro A a
        have w := notchHinge g (by omega) a.1 a.2
        exact ⟨⟨w.top,ih w (by omega)⟩,notchBelow a.1 _ _⟩
      exact fun _ _ _ _ v => notchUp _ _ v

theorem slotFixed (g : Slot V t) (l : k < t) : phi k (apex V t) = apex V t :=
  hingeFixed g.hinge l

#print axioms notchSlot
#print axioms slotFixed
end IHMS2.Ledge
