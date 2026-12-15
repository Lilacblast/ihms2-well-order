import IHMS2Bounds.StandardIndex
namespace IHMS2.Level
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

def Fixed (e : Matrix → Matrix) (A : Matrix) := Std A ∧ e A = A

noncomputable def phi : Nat → Matrix → Matrix
  | 0 => enumerate
  | k+1 => listBy (Fixed (phi k))

def Family : Nat → Matrix → Prop
  | 0 => Tree
  | k+1 => Fixed (phi k)

def AtLevel (k : Nat) := Lists (phi k) (Family k) ∧
  ∀ {V n}, Bank V n → k < n → phi k (summit V n) = summit V n

theorem atLevel (k) : AtLevel k := by
  induction k with
  | zero =>
    have t : Lists (phi 0) (Family 0) := by rw [phi,Family];exact trees
    refine ⟨t,?_⟩
    intro V n g _
    apply t.fixed (f:=rung V n) (by rw [Family];exact g.tree)
    · intro A a;rw [Family];exact g.rungTree a.1 a.2
    exact fun _ _ _ _ l => rungUp _ _ l
  | succ k ih =>
    have t : Lists (phi (k+1)) (Family (k+1)) := by
      rw [phi,Family]
      apply listBySpec (f:=rail (k+1)) (P:=Fixed (phi k)) (fun _ m => m.1) _ (fun _ _ => railUp _)
      intro A a
      have r := railSpec a (Nat.succ_pos k)
      exact ⟨r.top,ih.2 r (Nat.lt_succ_self _)⟩
    refine ⟨t,?_⟩
    intro V n g l
    cases n with
    | zero => omega
    | succ n =>
      rw [Family] at t
      apply t.fixed (f:=rung V (n+1)) ⟨g.top,ih.2 g (by omega)⟩
      · intro A a
        have b := g.descend (by omega) a.1 a.2
        have z := g.rungTree a.1 a.2
        refine ⟨⟨z.1.std,?_⟩,z.2⟩
        rw [rungEq]
        exact ih.2 b (by omega)
      exact fun _ _ _ _ v => rungUp _ _ v

theorem phiLists (k) : Lists (phi k) (Family k) := (atLevel k).1

theorem phiSign (k) (a : Std A) (b : Std B) :
    MatLT (phi k A) (phi k B) ↔ MatLT A B := (phiLists k).sign a b

theorem phiRange (k B) :
    (∃ A, Std A ∧ phi (k+1) A = B) ↔ Std B ∧ phi k B = B := by
  change _ ↔ Fixed (phi k) B
  rw [← Family]
  exact ⟨by rintro ⟨A,a,rfl⟩; exact (phiLists (k+1)).inSet a,(phiLists _).onto⟩

theorem summitFixed (b : Bank V n) (l : k < n) : phi k (summit V n) = summit V n :=
  (atLevel k).2 b l

theorem indexOne : Family 1 = Eps := by rw [Family,phi];rfl

#print axioms phiLists
#print axioms phiSign
#print axioms phiRange
#print axioms summitFixed
end IHMS2.Level
