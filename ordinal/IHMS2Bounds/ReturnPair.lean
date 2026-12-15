import IHMS2Bounds.RepeatSuffix
namespace IHMS2.Ridge
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem lowerHinge (g : Hinge V t) (x : 0 < n) (b : n ≤ t) : Hinge V n := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le b with e|e
    · subst n;exact g
    have a := takeStd g.top (List.prefix_append V _)
    have y : After V t V := ⟨List.prefix_refl _,by intro i u l;omega⟩
    apply ih _ (by omega)
    exact ⟨hingeExists g (by omega) a y (extend V _ (by simp)),g.pos,by omega,g.core,
      fun i r l z => g.mid i r l (by omega)⟩

structure LastPair (A : Matrix) (d : Nat) : Prop where
  loc : LastAt A d 1
  size : d+1 < A.length
  first : ∀ j, rows A j d = ones 2 j
  second : ∀ j, rows A j (d+1) = double j

theorem LastPair.pairing (s : LastPair V d) (g : Hinge V t) (l : 2 ≤ t) :
    Reset V := by
  refine ⟨?_,g.pos,g.core⟩
  have z := repeatSuffix (bareTip (lowerHinge g (by decide : 0 < 2) l)) s.loc
  apply takeStd z
  have h := s.size
  obtain ⟨n,w⟩ := Nat.exists_eq_add_of_le (show 2 ≤ V.length-d by omega)
  rw [w,colsAdd,stepCols,stepCols,show cols (rows V) (d+1+1) 0 = [] by rfl,
    funext s.first,funext s.second]
  exact ⟨_,List.append_assoc _ _ _⟩

theorem LastPair.more (s : LastPair V d) (A) (l : 2 ≤ t) :
    LastPair (graft V t A) d := by
  have b := s.loc.1
  have u := s.size
  refine ⟨⟨by simp [graft];omega,(preRows b _ _).trans s.loc.2.1,?_⟩,
    by simp [graft];omega,fun _ => (preRows b _ _).trans (s.first _),
    fun _ => (preRows u _ _).trans (s.second _)⟩
  intro i m w
  rcases Nat.lt_or_ge i V.length with h|h
  · rw [graft,preRows h];exact s.loc.2.2 i m h
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [graft,List.length_append,liftLen] at w
  rw [slotCell _ _ (by omega)]
  simp [inc];omega

theorem LastPair.child (s : LastPair V d) (g : Hinge V t) (l : 3 ≤ t)
    (a : Std A) (b : MatLT A (apex V t)) : Reset (graft V t A) := by
  cases t with
  | zero => omega
  | succ t =>
    exact (s.more A (by omega : 2 ≤ t+1)).pairing (notchHinge g (by omega) a b) (by omega)

#print axioms LastPair.child
end IHMS2.Ridge
