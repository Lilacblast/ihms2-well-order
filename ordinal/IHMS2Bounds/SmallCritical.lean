import IHMS2Bounds.HingeCritical
namespace IHMS2.Sill
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem peakCritical (a : Tree A) (size : 1 < A.length) : Critical (nextPeak A) := by
  have q := (stampBase a).slot.hinge
  have h : 1 < (Numbered.stamp 0 A).length := by rw [Numbered.size];exact size
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (show (Numbered.stamp 0 A).length ≠ 0 by omega)
  change Critical (apex (Numbered.stamp 0 A) (Numbered.stamp 0 A).length)
  rw [e] at q h ⊢
  exact hingeCritical q (by omega)

theorem firstWitness : Critical [zero,ones 2,tip 2] ∧
    MatLT [zero,ones 2,tip 2] [zero,ones 3] := by
  have x : Tree [zero,ones 1] :=
    ⟨(Public.topSharp 0).1,by simp,apexSingle 0⟩
  have eq : Numbered.mark 0 zero = zero := by funext j;cases j <;> rfl
  have e : nextPeak [zero,ones 1] = [zero,ones 2,tip 2] := by
    change [Numbered.mark 0 zero,tip 1,tip 2] = _
    rw [eq,twoTip]
  refine ⟨e ▸ peakCritical x (by decide),.rest (.first ⟨2,?_,by decide⟩)⟩
  intro i b;simp [ones,b,show i < 3 by omega]

theorem witnessCritical (a : Std A) : Critical (witness (A ++ [zero])) := by
  apply peakCritical (numberedAll (addZero a))
  simp [Numbered.size]

noncomputable def gamma := listBy Critical

theorem gammaLists : Lists gamma Critical :=
  listBySpec (f:=fun A => witness (A ++ [zero])) (fun _ h => h.1.std)
    (fun _ a => witnessCritical a) (fun _ _ a b l =>
      (witnessSign (addZero a) (addZero b)).mpr (nextIncreasing l))

theorem gammaZeroBound : MatLT (gamma []) [zero,ones 3] := by
  have h := gammaLists.least [] .zero _ ⟨firstWitness.1,fun _ b => by cases b.2⟩
  rcases (matTri _ _).resolve_left h with e|l
  · rw [← e];exact firstWitness.2
  exact matTrans l firstWitness.2

#print axioms firstWitness
#print axioms gammaLists
#print axioms gammaZeroBound
end IHMS2.Sill
