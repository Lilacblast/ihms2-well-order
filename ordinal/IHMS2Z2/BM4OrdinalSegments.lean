import IHMS2Z2.BM4OrdinalComparison
import IHMS2Bounds.BashicuSparseIdeal

namespace IHMS2.OrdinalComparison
open Columns Copies Certificate Forest BM4Bridge

/-- The actual numerical comparison for a fixed row bound. -/
def numerical (m i j : Nat) := Address.cmp m i j = true

def termAt (m i : Nat) : FiniteTerm := ⟨Address.matrix m i, (Address.member m i).1⟩

def seedAt (m : Nat) : FiniteTerm := ⟨start m,(apexB m).sound.1⟩

theorem reads (m i j : Nat) : numerical m i j ↔ earlier (termAt m i) (termAt m j) :=
  Address.cmpIff

instance numericalWO (m : Nat) : IsWellOrder Nat (numerical m) where
  wf := Subrelation.wf (fun {i j} => (reads m i j).mp) (InvImage.wf (termAt m) finiteWO.wf)
  trichotomous i j h k := by
    rcases matTri (Address.matrix m i) (Address.matrix m j) with t | t | t
    · exact False.elim (h (Address.cmpIff.mpr t))
    · exact Address.injective t
    exact False.elim (k (Address.cmpIff.mpr t))

noncomputable def rowOrdinal (m : Nat) := Ordinal.type (numerical m)

noncomputable def segment (m : Nat) : PrincipalSeg (numerical m) earlier where
  toRelEmbedding := RelEmbedding.ofMonotone (termAt m) (fun i j => (reads m i j).mp)
  top := seedAt m
  mem_range_iff_rel' := by
    intro x
    change (∃ i, termAt m i = x) ↔ MatLT x.val (start m)
    constructor
    · rintro ⟨i,rfl⟩
      exact (Crown.rowSegment (Address.member m i).1 m).mp (Address.member m i).2
    intro t
    obtain ⟨i,h⟩ := Address.onto (m := m) ⟨x.property,(Crown.rowSegment x.property m).mpr t⟩
    exact ⟨i,Subtype.ext h⟩

theorem row_eq (m : Nat) : rowOrdinal m = Ordinal.typein earlier (seedAt m) :=
  (Ordinal.typein_top (segment m)).symm

theorem row_lt (m : Nat) : rowOrdinal m < ihms2Ordinal := by
  rw [row_eq]
  exact Ordinal.typein_lt_type earlier _

theorem row_strict : StrictMono rowOrdinal := by
  intro m n mn
  rw [row_eq,row_eq,Ordinal.typein_lt_typein]
  apply (Crown.rowSegment (seedAt m).property n).mp
  change Below n [Columns.zero,ones (m+1)]
  intro x hx i hi
  rcases List.mem_cons.mp hx with rfl | hx
  · rfl
  obtain rfl := List.mem_singleton.mp hx
  exact if_neg (Nat.not_lt_of_ge (Nat.le_trans mn hi))

theorem finite_sup : ihms2Ordinal = ⨆ m, rowOrdinal m := by
  apply le_antisymm _ (Ordinal.iSup_le fun m => (row_lt m).le)
  apply le_of_not_gt
  intro lt
  obtain ⟨x,h⟩ := Ordinal.typein_surj earlier lt
  obtain ⟨m,b⟩ := stdBounded x.property
  have l : Ordinal.typein earlier x < rowOrdinal m := by
    rw [row_eq,Ordinal.typein_lt_typein]
    exact (Crown.rowSegment x.property m).mp b
  rw [h] at l
  exact l.not_ge (Ordinal.le_iSup rowOrdinal m)

instance wholeWO : IsWellOrder Public.Term Public.smaller where
  wf := Public.wellFounded
  trichotomous x y h k := (Public.standardWellOrder.2.2.2 x y).resolve_right
    (fun cases => cases.elim h k)

def limit : Public.Term := ⟨none,.limit⟩

noncomputable def finiteSegment : PrincipalSeg earlier Public.smaller where
  toRelEmbedding := RelEmbedding.ofMonotone
    (fun x : FiniteTerm => (⟨some x.val,x.property⟩ : Public.Term)) (fun _ _ e => e)
  top := limit
  mem_range_iff_rel' := by
    rintro ⟨_ | a,ok⟩
    · constructor
      · rintro ⟨x,e⟩
        cases (show some x.val = none from congrArg Subtype.val e)
      exact fun e => False.elim e
    exact ⟨fun _ => trivial,fun _ => ⟨⟨a,ok⟩,rfl⟩⟩

theorem with_limit : Ordinal.type Public.smaller = ihms2Ordinal + 1 := by
  have e : Ordinal.typein Public.smaller limit = ihms2Ordinal := Ordinal.typein_top finiteSegment
  rw [← e,← Order.succ_eq_add_one]
  apply le_antisymm _ (Order.succ_le_of_lt (Ordinal.typein_lt_type _ _))
  apply le_of_not_gt
  intro h
  obtain ⟨x,hx⟩ := Ordinal.typein_surj Public.smaller h
  have l : Ordinal.typein Public.smaller limit < Ordinal.typein Public.smaller x := by
    rw [hx]
    exact Order.lt_succ _
  have bad := (Ordinal.typein_lt_typein _).mp l
  rcases x with ⟨_ | a,ok⟩ <;> exact False.elim bad

theorem equality_iff_strict_rows : ihms2Ordinal = Z2BM4.z2Ordinal ↔
    ∀ m, rowOrdinal m < Z2BM4.z2Ordinal := by
  constructor
  · intro e m
    rw [← e]
    exact row_lt m
  intro all
  apply le_antisymm _ lower
  rw [finite_sup]
  exact Ordinal.iSup_le fun m => (all m).le

open YesMetaZFC.BMS StabilityFrame Z2BM4

/-- Whenever all of an initial segment uses ordinary roots, its
    ordinal is the position of the same seed in the generated order. -/
theorem same_segment (m : Nat)
    (full : ∀ A, Box Forest.Std m A → Bashicu.Term Bashicu.short A) :
    ∃ b : GeneratedArray, code b = start m ∧
      rowOrdinal m = Ordinal.typein GeneratedStrictDescent b := by
  obtain ⟨b,hb⟩ := (domain _).mp (apexB m)
  have hit (i : Nat) := (domain _).mp (full _ (Address.member m i))
  let g : Nat → GeneratedArray := fun i => Classical.choose (hit i)
  have hg (i) : code (g i) = Address.matrix m i := Classical.choose_spec (hit i)
  have mono (i j) (e : numerical m i j) : GeneratedStrictDescent (g i) (g j) := by
    apply earlierOfLt
    rw [hg,hg]
    exact Address.cmpIff.mp e
  let p : PrincipalSeg (numerical m) GeneratedStrictDescent :=
    { toRelEmbedding := RelEmbedding.ofMonotone g mono
      top := b
      mem_range_iff_rel' := by
        intro x
        change (∃ i, g i = x) ↔ Earlier x b
        rw [bm4_iff,hb,← Crown.rowSegment (BM4Bridge.std x) m]
        constructor
        · rintro ⟨i,rfl⟩
          rw [hg]
          exact (Address.member m i).2
        intro e
        obtain ⟨i,hi⟩ := Address.onto (m:=m) ⟨BM4Bridge.std x,e⟩
        exact ⟨i,codeInj ((hg i).trans hi)⟩ }
  exact ⟨b,hb,(Ordinal.typein_top p).symm⟩

theorem first_rows {m : Nat} (small : m ≤ 1) : rowOrdinal m < z2Ordinal := by
  obtain ⟨b,_,eq⟩ := same_segment m fun _ h =>
    (Bashicu.monoLine h.1 (fun x hx k hk => h.2 x hx k (small.trans hk))).1
  rw [eq,z2_eq_bm4]
  exact Ordinal.typein_lt_type _ _

theorem equality_iff_remaining_rows : ihms2Ordinal = z2Ordinal ↔
    ∀ m, 2 ≤ m → rowOrdinal m < z2Ordinal := by
  rw [equality_iff_strict_rows]
  exact ⟨fun h m _ => h m,fun h m =>
    (Nat.lt_or_ge m 2).elim (fun e => first_rows (Nat.le_of_lt_succ e)) (h m)⟩

#print axioms first_rows
#print axioms equality_iff_remaining_rows
#print axioms finite_sup
#print axioms with_limit
#print axioms equality_iff_strict_rows
end IHMS2.OrdinalComparison
