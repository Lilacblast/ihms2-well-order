import IHMS2Bounds.ReturnPair
namespace IHMS2.Ridge
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem lowTailUp (z : v 0 < t) (D : Matrix) (l : MatLT A B) :
    MatLT (liftWord t A ++ v::D) (liftWord t B ++ v::D) := by
  induction l with
  | shorter =>
    apply MatLT.first
    exact ⟨0,fun j l => by omega,Nat.lt_of_lt_of_le z (Nat.le_add_left _ _)⟩
  | first q =>
    obtain ⟨j,e,w⟩ := q
    exact .first ⟨j,fun i a => congrArg (· + inc t i) (e i a),Nat.add_lt_add_right w _⟩
  | rest _ ih => exact .rest ih

theorem tailUp (V) (z : v 0 < t) (D : Matrix) (l : MatLT A B) :
    MatLT (graft V t A ++ v::D) (graft V t B ++ v::D) := by
  rw [graft,graft,List.append_assoc,List.append_assoc,samePre]
  exact lowTailUp z D l

theorem tailBelow (V) (z : v 0 < t) (D : Matrix) (a : Std A) :
    MatLT (graft V t A ++ v::D) (apex V t) := by
  rw [apex,graft,List.append_assoc,samePre]
  cases A with
  | nil => exact .first ⟨0,fun _ w => by omega,z⟩
  | cons c cs =>
    have x : c = zero := funext (starts a.domain.1)
    subst c
    exact .first ⟨1,by intro j l;obtain rfl : j = 0 := by omega
                       exact Nat.zero_add _,Nat.zero_lt_one⟩

theorem LastPair.localMap (s : LastPair V d) (g : Hinge V t) (l : 3 ≤ t) :
    Local CommonFixed (apex V t) (fun A => pair (graft V t A)) := by
  have b : ones 2 0 < t := by simp [ones];omega
  exact ⟨fun A a => ⟨(s.child g l a.1 a.2).common,tailBelow V b _ a.1⟩,
    fun _ _ _ _ h => tailUp V b _ h⟩

theorem LastPair.omega (s : LastPair V d) (g : Hinge V t) (l : 3 ≤ t) :
    CommonFixed (apex V t) ∧ phiOmega (apex V t) = apex V t :=
  fixedByLocal g.tree (s.localMap g l)

#print axioms LastPair.omega
end IHMS2.Ridge
