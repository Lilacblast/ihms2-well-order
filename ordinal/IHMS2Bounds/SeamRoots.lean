import IHMS2Bounds.FullCritical
namespace IHMS2.Sill
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

structure AtSeam (M N : Rows) (d n : Nat) : Prop where
  prev : Mountain N d
  agree : Unchanged N M n d
  low : M n d = 0
  one : N n d = 1
  cut : ∀ j, n < j → N j d = 0
  zero : IsPicked N n d 0

theorem AtSeam.root (a : AtSeam M N d n) (e : dad N n d = some t) : N n t = 0 := by
  have b := zeroDelta (a.prev.canon n) e (ordinaryRoot e).1
  have := a.one
  omega

theorem AtSeam.prior (a : AtSeam M N d n) (e : dad N n d = some t)
    (l : r < d) (w : r ∈ path M n d) (z : M n r = 0) : InR N n d t r := by
  have y : N n r = 0 := (a.agree.pre _ l _).trans z
  have b := a.root e
  refine ⟨⟨by rw [dadWhenZero y,dadWhenZero b],by rwa [a.agree.line]⟩,?_⟩
  intro j v
  rw [clearUp (a.prev.shorter (by omega)) y (by omega),
    clearUp (a.prev.shorter (Nat.le_of_lt (dadPath e).2)) b (by omega)]

theorem AtSeam.least (a : AtSeam M N d n) (e : dad N n d = some t)
    (f : InR N n d t r) (l : r < t) : Loses (Copies.trace M t) (Copies.trace M r) := by
  have b := (dadPath e).2
  have y : M n t = 0 := (a.agree.pre _ b _).symm.trans (a.root e)
  have less : Loses (Copies.trace M t) (bar M n t d) := by
    apply gateStart _ (by omega)
    rw [Nat.add_sub_of_le (Nat.le_of_lt b)]
    exact ptrLe (by rw [dadWhenZero a.low,dadWhenZero y])
  apply less.right
  intro w
  have low := (smallIff a.agree e a.cut a.prev f l).mpr w
  exact Nat.not_lt_zero _ (belowPicked e a.zero f low)

theorem outerClosed (a : AtSeam M N d n) (e : dad N n d = some t)
    (g : Mountain M p) (z : ∀ j, n < j → M j p = 0)
    (q : dad M n p = some s) (l : t < s)
    (m : InR M n p s t) (w : InR N n d t x) (b : x < t) (u : InR M n p s x)
    (loss : small M n p s x) : small M n p s t := by
  have f : Unchanged M M n p := ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩
  exact (smallIff f q z g m l).mpr
    ((a.least e w b).trans ((smallIff f q z g u (by omega)).mp loss))

#print axioms outerClosed
end IHMS2.Sill
