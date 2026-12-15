import IHMS2Bounds.SharedCone
namespace IHMS2.Routes
open Columns Copies Certificate
variable {M N : Rows} {A B C D E L R S T U V X Y Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
/-- A finite radix code for the current column only, starting with its lowest coordinate. -/
def digit (w : Nat) : Nat → Col → Nat
  | 0,_ => 0
  | n+1,c => c 0 * w^n + digit w n (fun j => c (j+1))

variable {c e : Col}

theorem digitBound (f : ∀ j, c j < w) (n) : digit w n c < w^n := by
  induction n generalizing c with
  | zero => simp [digit]
  | succ n ih =>
    have a := ih (c:=fun j => c (j+1)) (fun j => f _)
    have b := Nat.mul_le_mul_right (w^n) (show c 0 + 1 ≤ w from f 0)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm w (w^n)] at b
    rw [digit,Nat.pow_succ];omega

theorem digitIncrease (f : ∀ j, c j < w) (g : ∀ j, n ≤ j → e j = 0) (l : ColLT c e) :
    digit w n c < digit w n e := by
  induction n generalizing c e with
  | zero =>
    obtain ⟨j,_,v⟩ := l
    rw [g _ (Nat.zero_le _)] at v;omega
  | succ n ih =>
    obtain ⟨j,a,v⟩ := l
    rw [digit,digit]
    cases j with
    | zero =>
      have b := digitBound (c:=fun j => c (j+1)) (fun j => f _) n
      have z := Nat.mul_le_mul_right (w^n) (show c 0 + 1 ≤ e 0 from v)
      rw [Nat.add_mul,Nat.one_mul] at z;omega
    | succ j =>
      rw [a 0 (by omega)]
      exact Nat.add_lt_add_left (ih (c:=fun i => c (i+1)) (e:=fun i => e (i+1))
        (fun i => f _) (fun i l => g (i+1) (by omega))
        ⟨j,fun i t => a (i+1) (by omega),v⟩) _

structure Pivot (T A : Matrix) (p : Nat) : Prop where
  target : p < T.length
  source : p < A.length
  change : ∃ j, First (rows T) (rows A) p j

def score (w n p : Nat) (A : Matrix) :=
  (w-1-p)*w^n + digit w n (fun j => rows A j p)

theorem Pivot.positive (a : Pivot T A p) (g : Legal A) : 0 < p := by
  obtain ⟨j,_,_,v⟩ := a.change
  have := positionBound g a.source j;omega

theorem Pivot.bound (a : Pivot T A p) (g : Legal A) (n) :
    score T.length n p A < (T.length-1)*T.length^n := by
  have l := a.positive g
  have w := a.target
  have b := digitBound (w:=T.length) (c:=fun j => rows A j p)
    (fun j => Nat.lt_of_le_of_lt (positionBound g a.source j) w) n
  have v := Nat.mul_le_mul_right (T.length^n)
    (show T.length-1-p+1 ≤ T.length-1 by omega)
  rw [Nat.add_mul,Nat.one_mul] at v
  unfold score;omega

theorem Pivot.forward (a : Pivot T A p) (b : Pivot T B i) (g : Valid n A)
    (f : Legal B) (pre : SameUntil (rows A) (rows B) p)
    (d : ColLT (fun j => rows B j p) (fun j => rows A j p)) :
    score T.length n i B < score T.length n p A := by
  obtain ⟨j,z,_,_⟩ := a.change
  obtain ⟨h,_,_,t⟩ := b.change
  have pw := a.target
  have iw := b.target
  have c (j) := Nat.lt_of_le_of_lt (positionBound f b.source j) iw
  unfold score
  rcases Nat.lt_trichotomy i p with e|e|e
  · rw [z _ e,pre _ e] at t;omega
  · subst i
    exact Nat.add_lt_add_left (digitIncrease c (fun _ l => atRow g.bound a.source l) d) _
  have h := Nat.mul_le_mul_right (T.length^n)
    (show T.length-1-i+1 ≤ T.length-1-p by omega)
  rw [Nat.add_mul,Nat.one_mul] at h
  have u := digitBound (c:=fun j => rows B j i) c n
  omega

#print axioms digitIncrease
#print axioms Pivot.bound
#print axioms Pivot.forward
end IHMS2.Routes
