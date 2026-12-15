import IHMS2Bounds.PairEmbedding
namespace IHMS2.Ridge
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

abbrev mount (V A : Matrix) := joinV V (ones 2) A

theorem mountLen (V A) : (mount V A).length = V.length + A.length := by
  simp [mount,joinV]

theorem mountRow (V) (l : i < A.length) (j) :
    rows (mount V A) j (V.length+i) = rows A j i + ones 2 j := by
  rw [mount,joinV,postRows,plusRead _ _ l]

theorem singleMount (v : Single V) (A) : Single (mount V A) := by
  intro i b l
  rcases Nat.lt_or_ge i V.length with q|q
  · rw [mount,joinV,preRows q];exact v i b q
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le q
  rw [mountLen] at l
  rw [mountRow _ (by omega)]
  exact Nat.succ_pos _

theorem mountHinge (v : Single V) (y : Legal A) (z : A ≠ [])
    (top : Std (apex (mount V A) t)) (w : 0 < t) : Hinge (mount V A) t := by
  have b := List.length_pos_iff.mpr z
  refine ⟨top,by rw [mountLen];omega,w,singleMount v A,?_⟩
  intro i a l u m
  rw [mountLen] at l
  rcases Nat.lt_or_ge i V.length with q|q
  · have h := m (V.length+0) q (by rw [mountLen];omega)
    rw [mountRow _ b,starts y] at h
    exact False.elim (Nat.not_lt_of_ge (singleMount v A i a (by rwa [mountLen])) h)
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le q
  rw [mountRow _ (by omega)]
  exact Nat.succ_pos _

def ready (V A : Matrix) (p : Nat) (c : Col) :=
  mount V (cols (rows A) 0 p) ++ [c]

theorem readyLen (V A p c) : (ready V A p c).length = V.length+p+1 := by
  rw [ready,List.length_append,mountLen,colsSize];rfl

theorem readyStep {v' : Col} (v : Single V) (b : 0 < V.length) (a : Valid 2 A)
    (l : A.length = p+1) (act : Active h (fun j => rows A j p))
    (e : dad (rows A) h p = some s) (pick : IsPicked (rows A) h p r)
    (std : Std (ready V A p v')) (f : ∀ j, j ≤ h → v' j = rows A j p + ones 2 j)
    (off : ∀ j, h < j → v' j = 0) (k) :
    Public.FS (some (ready V A p v')) k
      (some (mount V (output (rows A) h p s r k))) := by
  let M := rows (ready V A p v')
  have sl := (dadPath e).2
  have len := readyLen V A p v'
  have mt : Mountain M (V.length+p) := std.domain.1 _ (by omega)
  have pre (i) (w : i < V.length) (j) : M j i = rows V j i := by
    simp only [M,ready,mount,joinV,List.append_assoc,preRows w]
  have last (j) : M j (V.length+p) = v' j := by
    have q := postRows (mount V (cols (rows A) 0 p)) [v'] j 0
    rw [mountLen,colsSize,Nat.add_zero] at q;exact q
  have act' : Active h (fun j => M j (V.length+p)) := by
    refine ⟨?_,fun j w => (last j).trans (off j w)⟩
    change 0 < M h (V.length+p)
    rw [last,f h (Nat.le_refl _)]
    exact Nat.lt_of_lt_of_le act.1 (Nat.le_add_right _ _)
  have z : Bridge M (rows A) V.length p h 2 := by
    refine ⟨mt,⟨starts std.domain.1,?_⟩,b,by decide,by omega,starts a.1,?_,
      fun j w => (last _).trans (f j w),act,act'⟩
    · intro i u w j q
      obtain rfl : j = 0 := by omega
      rw [pre _ w];exact v i u w
    intro i u j
    rw [show M = rows (ready V A p v') from rfl,ready,
      preRows (by rw [mountLen,colsSize];omega),mountRow _ (by rw [colsSize];omega),colsRead _ u]
  have hh : h < 2 := Nat.lt_of_not_ge fun x =>
    Nat.ne_of_gt act.1 (atRow a.2 (by omega) x)
  obtain ⟨x,g⟩ := pickExists (mt.canon h) act'.1
  obtain rfl := (z.pick e pick g).resolve_right (fun t => Nat.ne_of_lt hh t.1)
  have y := z.outputEq e (pickIn e pick) k
  rw [equalLen (show SameUntil M (rows V) V.length from pre),rowsCols] at y
  rw [mount,← y]
  exact .expand len (.copy _ _ _ act' (z.parent e) g)

#print axioms readyStep
end IHMS2.Ridge
