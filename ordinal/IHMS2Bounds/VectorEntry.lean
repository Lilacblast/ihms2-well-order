import IHMS2Bounds.VectorExterior
namespace IHMS2.Hill
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem Span.hit (g : Span M Y d p h n) (a : Std A)
    (lt : MatLT A (joinV (cols M 0 d) (ones n) A))
    (l : p < A.length) (u : Unchanged Y (rows A) h p) (z : Y h p = rows A h p + 1) :
    ∃ k B, Next M (d+p) k B ∧ ¬MatLT B (joinV (cols M 0 d) (ones n) A) := by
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
    rcases g.pick e f v with rfl|⟨rfl,rfl⟩
    · refine ⟨k,_,.copy h (d+s) (d+r) g.active' t v,?_⟩
      rwa [g.outputEq e (pickIn e f),joinVSign]
    obtain ⟨i,w⟩ := g.exterior a lt l u z e v
    exact ⟨i,_,.copy h (d+s) 0 g.active' t v,matAsym w⟩

theorem joinCell (V v) (l : i < A.length) (j) :
    rows (joinV V v A) j (V.length+i) = rows A j i + v j := by
  rw [joinV,postRows,plusRead _ _ l]

theorem alongBank (v : Bank V n) (a : Std A) (l : p < A.length) (w : 0 < p)
    (q : Mountain M (V.length+p)) (u : Unchanged M (rows (joinV V (ones n) A)) h (V.length+p))
    (y : M h (V.length+p) = rows (joinV V (ones n) A) h (V.length+p)+1)
    (off : ∀ j, h < j → M j (V.length+p) = 0) (lt : MatLT A (summit V n)) :
    ∃ k B, Next M (V.length+p) k B ∧ ¬MatLT B (joinV V (ones n) A) := by
  let Y := tight (rows A) h p
  have b := unchanged (rows A) h p
  have pre : SameUntil M (rows V) V.length := by
    intro i t j
    rw [u.pre _ (by omega),joinV,preRows t]
  have rise : Y h p = rows A h p + 1 := by simp [Y,tight]
  have f : Span M Y V.length p h n := by
    refine ⟨q,⟨?_,?_⟩,v.pos,v.depth,w,fun j => (b.pre _ w j).trans (starts a.domain.1 j),
      ?_,?_,⟨by change 0 < Y h p;omega,?_⟩,⟨by change 0 < M h (V.length+p);omega,off⟩⟩
    · intro j;rw [pre 0 v.pos,← preRows v.pos [ones (n+1)]]
      exact starts v.top.domain.1 j
    · intro i z d j r;rw [pre i d];exact v.fill _ z d _ r
    · intro i il j;rw [u.pre _ (by omega),joinCell _ _ (Nat.lt_trans il l)]
      exact congrArg (· + ones n j) (b.pre i il j).symm
    · intro j jl
      rcases Nat.lt_or_eq_of_le jl with t|rfl
      · rw [u.below j t,joinCell _ _ l];exact congrArg (· + ones n _) (b.below j t).symm
      rw [y,joinCell _ _ l,rise];omega
    intro j t
    simp [Y,tight,t,Nat.ne_of_gt t,Nat.not_lt_of_ge (Nat.le_of_lt t)]
  have step := f.hit a (by rw [equalLen pre,rowsCols];exact v.rise a lt) l b rise
  rwa [equalLen pre,rowsCols] at step

#print axioms Span.hit
#print axioms alongBank
end IHMS2.Hill
