import IHMS2Bounds.OffsetSelection
namespace IHMS2.Arc
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem Offset.wholeWith (g : Offset M Y d p h v) (c : Buffer M d n v) : Solid M n (d+p) := by
  refine ⟨c.start.start,?_⟩
  intro i b l j u
  rcases Nat.lt_or_ge i d with w|w
  · exact c.start.pos _ b w _ u
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le w
  rw [g.pre _ (by omega)]
  exact Nat.add_pos_right _ (c.high _ u)

theorem Offset.lowTargetWith (g : Offset M Y d p n v) (c : Buffer M d n v) (e : dad Y n p = some s)
    (f : IsPicked M n (d+p) 0) : Y n p = 1 := by
  have same := (pickIn (g.parent e) f).1.1
  rw [dadWhenZero (c.start.start n)] at same
  have w := g.mt.canon n (d+p) (Nat.le_refl _)
  have u := g.mt.canon n (d+s) (Nat.add_le_add_left (Nat.le_of_lt (dadPath e).2) d)
  rw [← same] at u
  rw [g.parent e,g.edge _ (Nat.le_refl _),c.clear _ (Nat.le_refl _)] at w
  simp [Option.elim,u] at w
  exact w

theorem Offset.aboveWith (c : Buffer M d n v) (dep : 0 < n) (i) (b : 0 < i)
    (l : i < (joinV (cols M 0 d) v A).length) :
    0 < rows (joinV (cols M 0 d) v A) 0 i := by
  rcases Nat.lt_or_ge i (cols M 0 d).length with t|t
  · rw [joinV,preRows t]
    rw [colsSize] at t
    rw [colsRead M t]
    exact c.start.pos _ b t _ dep
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le t
  simp only [joinV,List.length_append,plusSize] at l
  rw [joinV,postRows,plusRead _ _ (by omega)]
  exact Nat.add_pos_right _ (c.high _ dep)

theorem Offset.exteriorWith (g : Offset M Y d p n v) (c : Buffer M d n v) (dep : 0 < n) (a : Std A)
    (lt : MatLT A (joinV (cols M 0 d) v A)) (l : p < A.length)
    (u : Unchanged Y (rows A) n p) (z : Y n p = rows A n p + 1)
    (e : dad Y n p = some s) (f : IsPicked M n (d+p) 0) :
    ∃ k, MatLT (joinV (cols M 0 d) v A) (output M n (d+p) (d+s) 0 k) := by
  let B := joinV (cols M 0 d) v A
  let value := fun j => v j + anchor (rows A) p j
  have zeroN : rows A n p = 0 := by have := g.lowTargetWith c e f;omega
  have add (j) : value j = if j < n then M j (d+p) else 0 := by
    by_cases w : j < n
    · rw [if_pos w,g.edge _ (Nat.le_of_lt w),u.below j w]
      exact Nat.add_comm _ _
    simp [w,value,c.clear _ (Nat.le_of_not_gt w),anchor,clearUp (a.domain.1 p l) zeroN (Nat.le_of_not_gt w)]
  let P := cols M 0 (d+p)
  have rise : MatLT B (joinV P value B) := by
    have t := plusUp (suffixShift a (Offset.aboveWith c dep) lt l) v
    rw [plusAdd] at t
    have eq : B = P ++ plusWord v (cols (drop (rows A) p) 0 (A.length-p)) := by
      unfold P
      rw [g.parts,equalLen u.pre]
      unfold B joinV
      conv => lhs;arg 2;arg 2;rw [splitAtIndex l]
      rw [plusJoin,List.append_assoc]
    rw [eq,joinV]
    apply (samePre _).mpr
    rw [← eq];exact t
  have len : 1 ≤ P.length := by rw [show P = _ from rfl,colsSize];have := g.inside;omega
  refine ⟨B.length,?_⟩
  rw [(g.wholeWith c).copies g.mt (g.parent e) (pickIn (g.parent e) f).1 value add]
  apply blocksHit rise
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (B.length+1) len)

theorem Offset.hitWith (g : Offset M Y d p h v) (c : Buffer M d n v) (dep : 0 < n) (a : Std A)
    (lt : MatLT A (joinV (cols M 0 d) v A))
    (l : p < A.length) (u : Unchanged Y (rows A) h p) (z : Y h p = rows A h p + 1) :
    ∃ k B, Next M (d+p) k B ∧ ¬MatLT B (joinV (cols M 0 d) v A) := by
  obtain ⟨k,B,q,b⟩ := a.domain.2.1 Y p h l g.mountain u z g.active.2
  cases q with
  | pop w => have := w h;omega
  | copy j s r act e f =>
    have eq : j = h := by
      apply Nat.le_antisymm
      · exact Nat.le_of_not_gt (fun v => Nat.ne_of_gt act.1 (g.active.2 j v))
      exact Nat.le_of_not_gt (fun v => Nat.ne_of_gt g.active.1 (act.2 h v))
    subst j
    have t := g.parent e
    obtain ⟨x,v⟩ := pickExists (g.mt.canon h) g.active'.1
    rcases g.pickWith c e f v with rfl|⟨rfl,rfl⟩
    · refine ⟨k,_,.copy h (d+s) (d+r) g.active' t v,?_⟩
      rwa [g.outputEq e (pickIn e f),joinVSign]
    obtain ⟨i,w⟩ := g.exteriorWith c dep a lt l u z e v
    exact ⟨i,_,.copy h (d+s) 0 g.active' t v,matAsym w⟩

theorem Offset.whole (g : Offset M Y d p h v) (c : Rim M d n v) : Solid M n (d+p) :=
  g.wholeWith c.buffer

theorem Offset.lowTarget (g : Offset M Y d p n v) (c : Rim M d n v) (e : dad Y n p = some s)
    (f : IsPicked M n (d+p) 0) : Y n p = 1 :=
  g.lowTargetWith c.buffer e f

theorem Offset.above (c : Rim M d n v) (dep : 0 < n) (i) (b : 0 < i)
    (l : i < (joinV (cols M 0 d) v A).length) :
    0 < rows (joinV (cols M 0 d) v A) 0 i :=
  Offset.aboveWith c.buffer dep i b l

theorem Offset.exterior (g : Offset M Y d p n v) (c : Rim M d n v) (dep : 0 < n) (a : Std A)
    (lt : MatLT A (joinV (cols M 0 d) v A)) (l : p < A.length)
    (u : Unchanged Y (rows A) n p) (z : Y n p = rows A n p + 1)
    (e : dad Y n p = some s) (f : IsPicked M n (d+p) 0) :
    ∃ k, MatLT (joinV (cols M 0 d) v A) (output M n (d+p) (d+s) 0 k) :=
  g.exteriorWith c.buffer dep a lt l u z e f

theorem Offset.hit (g : Offset M Y d p h v) (c : Rim M d n v) (dep : 0 < n) (a : Std A)
    (lt : MatLT A (joinV (cols M 0 d) v A))
    (l : p < A.length) (u : Unchanged Y (rows A) h p) (z : Y h p = rows A h p + 1) :
    ∃ k B, Next M (d+p) k B ∧ ¬MatLT B (joinV (cols M 0 d) v A) :=
  g.hitWith c.buffer dep a lt l u z

#print axioms Offset.hit
end IHMS2.Arc
