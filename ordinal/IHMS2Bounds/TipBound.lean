import IHMS2Bounds.VeblenRows
namespace IHMS2.Ledge
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

def High (t : Nat) (c : Col) := t ≤ c 0 ∧ (c 0 = t → 0 < c 1)

def After (V : Matrix) (t : Nat) (A : Matrix) :=
  V <+: A ∧ ∀ i, V.length ≤ i → i < A.length → High t (fun j => rows A j i)

theorem highIff {c : Col} : High t c ↔ ¬ColLT c (tip t) := by
  constructor
  · rintro ⟨a,b⟩ ⟨j,e,l⟩
    cases j with
    | zero => exact Nat.not_lt_of_ge a l
    | succ j =>
      have q := b (e 0 (by omega))
      cases j with
      | zero => exact Nat.not_lt_of_ge q l
      | succ j =>
        have z : tip t (j+1+1) = 0 := by simp [tip,Numbered.mark,ones]
        rw [z] at l;omega
  intro h
  refine ⟨Nat.le_of_not_gt (fun u => h ⟨0,fun _ e => by omega,u⟩),?_⟩
  intro z
  apply Nat.lt_of_not_ge;intro v
  refine h ⟨1,?_,?_⟩
  · intro i e
    obtain rfl : i = 0 := by omega
    exact z
  change c 1 < 1
  omega

theorem High.more {c : Col} (l : t < c 0) : High t c :=
  ⟨Nat.le_of_lt l,fun z => False.elim (Nat.ne_of_gt l z)⟩

theorem After.pre (g : After V t A) (w : V.length ≤ B.length) (e : B <+: A) :
    After V t B := by
  refine ⟨List.prefix_of_prefix_length_le g.1 e w,?_⟩
  intro i b l
  obtain ⟨C,rfl⟩ := e
  have h := g.2 i b (by rw [List.length_append];omega)
  simp only [preRows l] at h
  exact h

theorem After.long (v : V <+: A) (b : After V t B) (l : MatLT A B) :
    V.length < B.length := by
  apply Nat.lt_of_not_ge;intro k
  have z := b.1.eq_of_length (Nat.le_antisymm b.1.length_le k)
  exact preNoninc v (by rwa [z])

theorem After.least (a : V <+: A) (b : After V t B) (l : MatLT A B) :
    ¬MatLT B (A ++ [tip t]) := by
  rcases gap l with ⟨m,f⟩|⟨i,j,u,w,e⟩
  · obtain ⟨tail,h⟩ := splitTarget m
    rw [← equalLen f,rowsCols] at h
    rw [h,samePre]
    have d := highIff.mp (b.2 _ a.length_le m)
    generalize (fun j => rows B j A.length) = c at d ⊢
    intro r
    cases r with
    | first e => exact d e
    | rest s => cases s
  have d : First (rows (A ++ [tip t])) (rows B) i j :=
    ⟨fun x k j => (preRows (Nat.lt_trans k u) _ j).trans (e.1 x k j),
     fun r q => (preRows u _ r).trans (e.2.1 r q),by rw [preRows u];exact e.2.2⟩
  have h := firstAt d (a:=(A++[tip t]).length) (by simp;omega) w
  rw [rowsCols,rowsCols] at h
  exact matAsym h

theorem After.up (a : V <+: A) (b : After V t B) (l : MatLT A B) :
    MatLT (apex A t) (apex B t) := by
  rcases (matTri _ _).resolve_left (b.least a l) with e|e
  · unfold apex;rw [← e];exact extend _ _ (by simp)
  exact extendRight e _

#print axioms After.least
end IHMS2.Ledge
