import IHMS2Bounds.NumberedColumns
namespace IHMS2.Numbered
open Columns Copies Spine Certificate
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m a : Nat}
theorem recordsId (a : Nat) {xs : List Nat} (q : xs.Pairwise (· < ·)) :
    records (fun i => a+i) xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨l,r⟩ := List.pairwise_cons.mp q
    rw [records,if_pos,ih r]
    exact fun y e => Nat.add_lt_add_left (l y e) _

@[simp] theorem linePath (a M j x) : path (line a M) (j+1) x = path M j x := by
  induction j with
  | zero => rw [path,path,path,line,recordsId _ List.pairwise_lt_range]
  | succ j ih => rw [path,ih,← show path M (j+1) x = records (line a M (j+1)) (path M j x) by rw [path];rfl]

@[simp] theorem lineDad (a M j x) : dad (line a M) (j+1) x = dad M j x := by
  rw [dad,linePath,dad]

@[simp] theorem lineZero (M x) :
    dad (line 0 M) 0 x = if x = 0 then none else some (x-1) := by
  rw [dad,linePath,path,List.range_succ,List.dropLast_append_cons]
  simp [List.getLast?_range]

theorem baseCanon (M p) : Canonical (line 0 M) 0 p := by
  intro x _
  cases x <;> simp [line]

theorem canonEq (M j p) : Canonical (line 0 M) (j+1) p ↔ Canonical M j p := by
  simp only [Canonical,lineDad,line]

theorem peers (a M j x y) : ChainPair (line a M) (j+1) x y ↔ ChainPair M j x y := by
  simp only [ChainPair,linePath,lineDad]

theorem tailEq (a M j x y) : OrderedTail (line a M) (j+1) x y ↔ OrderedTail M j x y := by
  constructor
  · intro h i l u
    apply h (i+1) (by omega)
    rintro (_|z) f t
    · omega
    exact u z (by omega) (by omega)
  rintro h (_|i) l u
  · omega
  exact h i (by omega) (fun z f t => u (z+1) (by omega) (by omega))

theorem mountain (M p) : Mountain (line 0 M) p ↔ Mountain M p := by
  constructor
  · intro g
    exact ⟨fun j => (canonEq _ _ _).mp (g.canon _),
      fun j x y l q => (tailEq 0 _ _ _ _).mp
        (g.law (j+1) x y l ((peers 0 _ _ _ _).mpr q))⟩
  intro g
  constructor
  · rintro (_|j)
    · exact baseCanon _ _
    exact (canonEq M j p).mpr (g.canon j)
  rintro (_|j) x y l q
  · have u := q.2
    rw [lineZero,lineZero] at u
    have : x = y := by split at u <;> split at u <;> simp_all <;> omega
    subst y;exact fun _ _ _ => Nat.le_refl _
  exact (tailEq _ _ _ _ _).mpr (g.law j x y l ((peers _ _ _ _ _).mp q))

theorem legal (L) : Legal (stamp 0 L) ↔ Legal L := by
  rw [asCols]
  constructor
  · intro g i l
    exact (mountain _ _).mp (g.ofCols l)
  exact fun g => legalCols (fun i l => (mountain _ _).mpr (g _ l))

theorem lineTmp (a M h p s r) : Tmp (line a M) (h+1) p s r ↔ Tmp M h p s r := by
  simp only [Tmp,linePath,lineDad]

theorem lineTail (a M h r s) : TailEq (line a M) (h+1) r s ↔ TailEq M h r s := by
  constructor
  · exact fun u j l => u (j+1) (by omega)
  rintro u (_|j) l
  · omega
  exact u j (by omega)

theorem linePhysical (M h p s) : physical (line 0 M) (h+1) p s = physical M h p s := by
  classical
  have u : (fun r => decide (Tmp (line 0 M) (h+1) p s r)) =
      (fun r => decide (Tmp M h p s r)) := by
    funext r;exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,lineTmp])
  have v : (fun r => decide (TailEq (line 0 M) (h+1) r s)) =
      (fun r => decide (TailEq M h r s)) := by
    funext r;exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,lineTail])
  unfold physical
  rw [u,v]

#print axioms linePath
#print axioms mountain
#print axioms legal
#print axioms linePhysical
end IHMS2.Numbered
