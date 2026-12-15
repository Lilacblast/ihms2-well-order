import IHMS2Bounds.LastDifference

namespace IHMS2.Certificate
open Columns Copies Spine
variable {M N Y : Rows} {L R T S : Matrix} {p n k i j b s r d t x y h u w m : Nat}

def Universal (T : Matrix) :=
  ∀ R, Legal R → Bounded R → MatLT T R →
    ∃ k S, Public.FS (some R) k (some S) ∧ ¬ MatLT S T

theorem lastCase (t : Tests T) (l : p < T.length)
    (f : First (rows T) M p j) (g : Mountain M p)
    (a : ∀ i, n ≤ i → M i p = 0) :
    ∃ k S, Next M p k S ∧ ¬MatLT S T := by
  obtain ⟨S,b⟩ := Next.exists g a 1
  have inc := f.2.2
  cases b with
  | pop z => have := z j;omega
  | copy h s r act e pick =>
    by_cases high : j < h ∨ rows T j p + 1 < M j p
    · exact ⟨1,_,.copy _ _ _ act e pick,matAsym (keepsDifference l f g act e pick high)⟩
    have jh : j = h := by
      apply Nat.le_antisymm _ (Nat.le_of_not_gt (fun b => high (.inl b)))
      exact Nat.le_of_not_gt (fun b => by have : M j p = 0 := act.2 _ b;omega)
    subst j
    exact t M p h l g ⟨f.1.flip,fun i v => (f.2.1 i v).symm⟩ (by omega) act.2

theorem universal (t : Tests T) : Universal T := by
  rintro R g ⟨n,a⟩ lt
  have pos : R.length ≠ 0 := by
    intro e;have z := List.length_eq_zero_iff.mp e;subst R;cases lt
  obtain ⟨p,v⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have l : p < R.length := by omega
  have off (j) (u : n ≤ j) := atRow a l u
  rcases beforeLast v lt with x|⟨j,w,f⟩
  · obtain ⟨S,z⟩ := Next.exists (g p l) off 0
    exact ⟨0,_,.expand v z,by rwa [eraseLast z]⟩
  obtain ⟨k,S,b,hit⟩ := lastCase t w f (g p l) off
  exact ⟨k,S,.expand v b,hit⟩

theorem raisedBound (a : Below n T) (l : p < T.length)
    (u : Unchanged Y (rows T) h p) (z : ∀ j, h < j → Y j p = 0) :
    Below (max n (h+1)) (cols Y 0 (p+1)) := by
  intro c m j b
  obtain ⟨x,r,rfl⟩ := List.mem_map.mp m
  have := List.mem_range.mp r
  simp only [Nat.zero_add]
  rcases Nat.lt_or_eq_of_le (show x ≤ p by omega) with v|v
  · exact (u.pre x v j).trans (atRow a (by omega) (by omega))
  subst x;exact z j (by omega)

theorem testsOfUniversal (a : Bounded T) (t : Universal T) : Tests T := by
  obtain ⟨n,a⟩ := a
  intro Y p h l g u inc z
  have f : First (rows T) Y p h :=
    ⟨u.pre.flip,fun j b => (u.below j b).symm,by omega⟩
  have lt := firstAt f l (Nat.lt_succ_self p)
  rw [rowsCols] at lt
  have ok := legalCols (w:=p+1) (fun _ v => g.shorter (Nat.le_of_lt_succ v))
  obtain ⟨k,S,b,hit⟩ := t _ ok ⟨_,raisedBound a l u z⟩ lt
  generalize eq : cols Y 0 (p+1) = R at b
  have len : R.length = p+1 := by rw [← eq,colsSize]
  cases b with
  | zero => simp at len
  | @expand _ q _ _ w step =>
    have e : q = p := Nat.succ.inj (w.symm.trans len)
    subst q R
    exact ⟨k,S,step.transfer (ok p (by simp)) (colsPrefix Y _).flip,hit⟩

theorem universalIff (a : Bounded T) : Universal T ↔ Tests T :=
  ⟨testsOfUniversal a,universal⟩

#print axioms lastCase
#print axioms universal
#print axioms universalIff
end IHMS2.Certificate
