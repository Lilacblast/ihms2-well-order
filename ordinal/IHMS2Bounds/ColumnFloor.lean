import IHMS2Bounds.EpsilonPoints
namespace IHMS2.Floor
open Columns Copies Spine Certificate Routes Forest Crown Spire
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

def Raised (n : Nat) (A : Matrix) : Prop :=
  ∀ i, 0 < i → i < A.length → ¬ColLT (fun j => rows A j i) (ones n)

structure Head (n : Nat) (A : Matrix) : Prop where
  std : Std A
  ne : A ≠ []
  high : Raised n A

theorem Raised.pre (g : Raised n A) (e : B <+: A) : Raised n B := by
  intro i v w
  obtain ⟨C,rfl⟩ := e
  have h := g i v (by rw [List.length_append];omega)
  simp only [preRows w] at h
  exact h

theorem Raised.single (g : Raised n A) (w : 0 < n) : Single A := by
  intro i v u
  apply Nat.pos_of_ne_zero
  intro z
  exact g _ v u ⟨0,fun _ h => by omega,by simp [ones,z,w]⟩

theorem Raised.lower (g : Raised n A) (b : h ≤ n) : Raised h A := by
  rintro i v w ⟨j,e,t⟩
  have l : j < h := by
    apply Nat.lt_of_not_ge;intro f
    simp [ones,Nat.not_lt_of_ge f] at t
  apply g _ v w
  exact ⟨j,fun k u => (e _ u).trans (by simp [ones,show k<h by omega,show k<n by omega]),
    by simpa [ones,l,show j<n by omega] using t⟩

theorem Head.tree (g : Head n A) (w : 0 < n) : Tree A :=
  ⟨g.std,g.ne,g.high.single w⟩

theorem firstStep (b : n ≤ m) : Raised n [zero,ones m] := by
  apply Raised.lower (n:=m) _ b
  intro i u v
  simp only [List.length_cons,List.length_nil] at v
  obtain rfl : i = 1 := by omega
  exact colIrrefl

theorem nextLeast (a : A ≠ []) (b : Raised n B) (l : MatLT A B) :
    ¬MatLT B (A ++ [ones n]) := by
  rcases gap l with ⟨m,f⟩|⟨i,j,u,v,e⟩
  · obtain ⟨tail,w⟩ := splitTarget m
    rw [← equalLen f,rowsCols] at w
    rw [w,samePre]
    have d := b _ (List.length_pos_iff.mpr a) m
    generalize (fun j => rows B j A.length) = c at d ⊢
    intro h
    cases h with
    | first e => exact d e
    | rest t => cases t
  have d : First (rows (A ++ [ones n])) (rows B) i j :=
    ⟨fun x w k => (preRows (Nat.lt_trans w u) _ k).trans (e.1 x w k),
     fun k q => (preRows u _ k).trans (e.2.1 k q),by rw [preRows u];exact e.2.2⟩
  have h := firstAt d (a:=(A++[ones n]).length) (by simp;omega) v
  rw [rowsCols,rowsCols] at h
  exact matAsym h

theorem successorUp (a : A ≠ []) (b : Raised n B) (l : MatLT A B) :
    MatLT (A ++ [ones n]) (B ++ [ones n]) := by
  rcases (matTri _ _).resolve_left (nextLeast a b l) with e|e
  · rw [← e];exact extend _ _ (by simp)
  exact extendRight e _

theorem firstRoot {c : Col} (a : Active h c) (z : c h = 1)
    (b : ¬ColLT c (ones n)) (w : c ≠ ones n) :
    ¬ ColLT (rootCopy h c zero) (ones n) := by
  rintro ⟨j,s,u⟩
  have low : j < n := by
    apply Nat.lt_of_not_ge;intro v
    simp [ones,Nat.not_lt_of_ge v] at u
  rcases Nat.lt_trichotomy j h with l|l|l
  · exact b ⟨j,fun k m => by simpa [rootCopy,show k<h by omega] using s k m,
      by simpa [rootCopy,l] using u⟩
  · subst j
    apply w
    funext k
    rcases Nat.lt_trichotomy k h with t|rfl|t
    · simpa [rootCopy,t] using s k t
    · simp [z,ones,low]
    rw [a.2 k t]
    by_cases f : k < n
    · exact False.elim (b ⟨h+1,fun i d => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ d) with p|p
        · simpa [rootCopy,p] using s i p
        rw [p,z];simp [ones,low],by rw [a.2 _ (by omega)];simp [ones,show h+1<n by omega]⟩)
    simp [ones,f]
  have e := s h l
  simp [rootCopy,zero,ones,show h < n by omega] at e

#print axioms nextLeast
#print axioms firstRoot
end IHMS2.Floor
