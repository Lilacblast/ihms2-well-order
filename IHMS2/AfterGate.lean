import IHMS2.TraceShift

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

def resumeAt (n : Nat) (A : Codes) : Codes :=
  fun j i => if i = 0 then star 0 else A j (n+i)

theorem Exact.loss (e : Exact A B C D) (m : Loses A B) : Loses C D := by
  obtain ⟨i,j,a,b⟩ := m
  exact ⟨i,j,e.orig a,(e i j (e.orig a)).2.mp b⟩

theorem Exact.order (e : Exact A B C D) : Loses A B ↔ Loses C D :=
  ⟨e.loss,e.back.loss⟩

theorem Exact.same (e : Exact A A C D) : C = D := by
  funext j i
  have m : EarlierCode A A i j := ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩
  exact (e i j (e.orig m)).1.mp rfl

theorem lowerDelay (l : b ≤ u) (n x y : Nat) :
    (edge b x = edge (u+n) y ↔ extendNum n (edge b x) = edge u y) ∧
    (lt (edge b x) (edge (u+n) y) ↔ lt (extendNum n (edge b x)) (edge u y)) := by
  unfold edge;split <;> split <;> split <;> simp [extendNum,lt] <;> omega

theorem delayExact (M : Rows) (l : b ≤ u) (n) :
    Exact (trace M b) (trace M (u+n)) (delayCode n (trace M b)) (resumeAt n (trace M u)) := by
  intro i j _
  by_cases eq : i = 0
  · simp [delayCode,castWord,trace,eq,extendNum,resumeAt]
  simp only [delayCode,castWord,trace,resumeAt,if_neg eq,if_neg (by omega : n+i ≠ 0),
    ← Nat.add_assoc]
  exact lowerDelay l n _ _

theorem resumeSign (e : Twin A B (n+1)) :
    Loses A B ↔ Loses (resumeAt n A) (resumeAt n B) := by
  constructor
  · rintro ⟨i,j,a,b⟩
    have fit : n < i := Nat.lt_of_not_ge (fun l => apart _ _ b (e i (by omega) j))
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt fit)
    refine ⟨k,j,earlierOf (fun t u v => ?_),?_⟩
    · unfold resumeAt
      split
      · rfl
      exact a.cell (by unfold BeforeCell at *;omega)
    simp only [resumeAt,if_neg (by omega : k ≠ 0)]
    exact b
  rintro ⟨i,j,a,b⟩
  have nz : i ≠ 0 := by
    intro eq; subst i;exact apart _ _ b rfl
  refine ⟨n+i,j,earlierOf (fun t u v => ?_),?_⟩
  · rcases Nat.lt_or_ge n t with l|l
    · have q := a.cell (i:=t-n) (j:=u) (by unfold BeforeCell at *;omega)
      simpa only [resumeAt,if_neg (by omega : t-n ≠ 0),
        Nat.add_sub_of_le (Nat.le_of_lt l)] using q
    exact e _ (by omega) _
  simpa only [resumeAt,if_neg nz] using b

theorem earlierCover (l : b ≤ u) (k : b ≤ q)
    (twin : Twin (trace M q) (trace M u) (n+1)) (order : ¬Loses (trace M u) (trace M q))
    (ok : ¬Loses (trace M b) (trace M (u+n))) :
    ¬Loses (trace M b) (trace M (q+n)) := by
  rw [(delayExact M k n).order]
  rw [(delayExact M l n).order] at ok
  exact noChain ok (fun low => order ((resumeSign twin.flip).mpr low))

theorem Repeat.seamResume (a : Repeat M h r d s) :
    resumeAt (r+d-s) (trace M s) = delayCode (r+d-s) (trace M r) := by
  have eq := delayExact M a.main.mem.le (r+d-s)
  rw [Nat.add_sub_of_le (Nat.le_of_lt a.site.near.2.1),a.ins.traceBase] at eq
  exact eq.same.symm

#print axioms delayExact
#print axioms earlierCover
#print axioms Repeat.seamResume
end IHMS2.Copies
