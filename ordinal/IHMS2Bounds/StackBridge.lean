import IHMS2Bounds.ClearRise
namespace IHMS2.Arc
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

abbrev stack (n : Nat) (V A : Matrix) := joinV V (ones n) A

theorem stackLen (n V A) : (stack n V A).length = V.length + A.length := by
  simp [stack,joinV]

theorem stackRow (V) (l : i < A.length) (j) :
    rows (stack n V A) j (V.length+i) = rows A j i + ones n j := by
  rw [stack,joinV,postRows,plusRead _ _ l]

def shelf (n : Nat) (V A : Matrix) (p : Nat) (c : Col) :=
  stack n V (cols (rows A) 0 p) ++ [c]

theorem shelfLen (n V A p c) : (shelf n V A p c).length = V.length+p+1 := by
  rw [shelf,List.length_append,stackLen,colsSize];rfl

theorem shelfStep {v' : Col} (v : Single V) (b : 0 < V.length) (a : Valid n A)
    (l : A.length = p+1) (act : Active h (fun j => rows A j p))
    (e : dad (rows A) h p = some s) (pick : IsPicked (rows A) h p r)
    (std : Std (shelf n V A p v')) (f : ∀ j, j ≤ h → v' j = rows A j p + ones n j)
    (off : ∀ j, h < j → v' j = 0) (k) :
    Public.FS (some (shelf n V A p v')) k
      (some (stack n V (output (rows A) h p s r k))) := by
  let M := rows (shelf n V A p v')
  have hh : h < n := Nat.lt_of_not_ge fun x =>
    Nat.ne_of_gt act.1 (atRow a.2 (by omega) x)
  have sl := (dadPath e).2
  have len := shelfLen n V A p v'
  have mt : Mountain M (V.length+p) := std.domain.1 _ (by omega)
  have pre (i) (w : i < V.length) (j) : M j i = rows V j i := by
    simp only [M,shelf,stack,joinV,List.append_assoc,preRows w]
  have last (j) : M j (V.length+p) = v' j := by
    have q := postRows (stack n V (cols (rows A) 0 p)) [v'] j 0
    rw [stackLen,colsSize,Nat.add_zero] at q;exact q
  have act' : Active h (fun j => M j (V.length+p)) := by
    refine ⟨?_,fun j w => (last j).trans (off j w)⟩
    change 0 < M h (V.length+p)
    rw [last,f h (Nat.le_refl _)]
    exact Nat.lt_of_lt_of_le act.1 (Nat.le_add_right _ _)
  have z : Bridge M (rows A) V.length p h n := by
    refine ⟨mt,⟨starts std.domain.1,?_⟩,b,by omega,by omega,starts a.1,?_,
      fun j w => (last _).trans (f j w),act,act'⟩
    · intro i u w j q
      obtain rfl : j = 0 := by omega
      rw [pre _ w];exact v i u w
    intro i u j
    rw [show M = rows (shelf n V A p v') from rfl,shelf,
      preRows (by rw [stackLen,colsSize];omega),stackRow _ (by rw [colsSize];omega),colsRead _ u]
  obtain ⟨x,g⟩ := pickExists (mt.canon h) act'.1
  obtain rfl := (z.pick e pick g).resolve_right (fun t => Nat.ne_of_lt hh t.1)
  have y := z.outputEq e (pickIn e pick) k
  rw [equalLen (show SameUntil M (rows V) V.length from pre),rowsCols] at y
  rw [stack,← y]
  exact .expand len (.copy _ _ _ act' (z.parent e) g)

theorem stackEnd (n V) (l : A.length = p+1) :
    stack n V A = shelf n V A p (Hill.bump (ones n) (fun j => rows A j p)) := by
  have t := colsOfLength l
  rw [colsEnd] at t
  conv => lhs;rw [← t]
  simp [shelf,stack,joinV,plusWord]

#print axioms shelfStep
end IHMS2.Arc
