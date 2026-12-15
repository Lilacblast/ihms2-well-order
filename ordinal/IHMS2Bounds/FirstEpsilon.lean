import IHMS2Bounds.CrownReflection
namespace IHMS2.Crown
open Columns Copies Spine Certificate Routes Forest
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

def inner (n : Nat) (c : Col) : Col := fun j => c j - ones n j

def Filled (n : Nat) (A : Matrix) :=
  ∀ i, 0 < i → i < A.length → ∀ j, j < n → 0 < rows A j i

theorem filledWrap (n : Nat) (A : Matrix) : Filled n (wrap n A) := by
  rintro (_|i) a l j u
  · omega
  simp [wrap] at l
  rw [readWrap _ _ l,ones,if_pos u];omega

theorem filledIff (n : Nat) (L : Matrix) :
    (Std L ∧ L ≠ [] ∧ Below n L ∧ Filled n L) ↔
    ∃ A, Std A ∧ Below n A ∧ wrap n A = L := by
  constructor
  · rintro ⟨t,e,b,f⟩
    cases L with
    | nil => contradiction
    | cons c cs =>
      have eq : c = zero := funext (starts t.domain.1)
      subst c
      have v : Below n (cs.map (inner n)) := by
        intro x u j l
        obtain ⟨r,q,rfl⟩ := List.mem_map.mp u
        simp [inner,b r (List.mem_cons_of_mem _ q) j l]
      have w : wrap n (cs.map (inner n)) = zero :: cs := by
        rw [wrap,List.map_map]
        have q : ∀ x, x ∈ cs → (shift n ∘ inner n) x = id x := by
          intro x m
          obtain ⟨i,l,rfl⟩ := List.mem_iff_getElem.mp m
          funext j
          apply Nat.sub_add_cancel
          by_cases h : j < n
          · have a := f (i+1) (Nat.succ_pos i) (Nat.succ_lt_succ l) j h
            simp [rows,List.getElem?_eq_getElem l] at a
            simpa [ones,h] using (show 1 ≤ cs[i] j from a)
          simp [ones,h]
        rw [List.map_inj_left.mpr q,List.map_id]
      exact ⟨_,(wrapIff v).mp (w.symm ▸ t),v,w⟩
  rintro ⟨A,t,b,rfl⟩
  exact ⟨wrapStd t b,by simp [wrap],wrapBound b,filledWrap _ _⟩

theorem unwrapOne (a : Tree A) (b : Below 1 A) :
    ∃ B, Std B ∧ Below 1 B ∧ wrap 1 B = A := by
  apply (filledIff _ _).mp
  refine ⟨a.std,a.ne,b,?_⟩
  intro i t l j h
  obtain rfl : j = 0 := by omega
  exact a.single _ t l

theorem firstPower (a : Std A) (b : Below 1 A) : enumerate A = wrap 1 A := by
  induction A using orderWF.induction with
  | h A ih =>
    rcases (matTri _ _).resolve_left (enumBound Nat.zero_lt_one a b) with e|l
    · exact e.symm
    obtain ⟨B,g,t,w⟩ := unwrapOne (enumTree a) ((enumHeight Nat.zero_lt_one a).mpr b)
    rw [← w,wrapSign] at l
    have z := enumUp g a l
    rw [ih B ⟨g,l⟩ g t,w] at z
    exact False.elim (matIrrefl z)

theorem firstFixed :
    Std [zero,ones 2] ∧ enumerate [zero,ones 2] = [zero,ones 2] ∧
    ∀ A, Std A → MatLT A [zero,ones 2] → MatLT A (enumerate A) := by
  refine ⟨(Public.topSharp 1).1,apexFixed Nat.zero_lt_one,?_⟩
  intro A g l
  rcases (matTri _ _).resolve_left (enumAbove g) with e|t
  · have b := congrArg List.length (e.symm.trans (firstPower g ((rowSegment g 1).mpr l)))
    simp [wrap] at b
  exact t

theorem ladderPower (k) : enumerate (diag 1 k) = diag 1 (k+1) :=
  (firstPower (diagStd _ _) (diagValid _ _).bound).trans (rise 1 k).symm

#print axioms filledIff
#print axioms firstPower
#print axioms firstFixed
#print axioms ladderPower
end IHMS2.Crown
