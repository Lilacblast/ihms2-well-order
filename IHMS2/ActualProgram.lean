import IHMS2.SourceSequence

namespace IHMS2.Copies
open Columns Spine

variable {M : Rows} {w h p s r k n i : Nat} {L N : Matrix}

theorem colsAdd (M : Rows) (i u v : Nat) :
    cols M i (u+v) = cols M i u ++ cols M (i+u) v := by
  simp [cols,List.range_add,Function.comp_def,Nat.add_assoc]

@[simp] theorem colsSize (M : Rows) (i n : Nat) : (cols M i n).length = n := by
  simp [cols]

theorem colsEnd (M : Rows) (p : Nat) :
    cols M 0 (p+1) = cols M 0 p ++ [fun j => M j p] := by
  rw [colsAdd,Nat.zero_add,stepCols];rfl

@[simp] theorem rowsCols (L : Matrix) : cols (rows L) 0 L.length = L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,stepCols]
    have eq : cols (rows (x::xs)) (0+1) xs.length = cols (rows xs) 0 xs.length := by
      simp [cols,rows,Nat.add_comm 1]
    rw [eq,ih];rfl

theorem allSizes (M : Rows) (w : Nat) : ∃ b, Lengths M w b := by
  have ex (x : Nat) : ∃ z, (x < z ∧ (w ≤ z ∨ M 0 z ≤ M 0 x)) ∧
      ∀ t, (x < t ∧ (w ≤ t ∨ M 0 t ≤ M 0 x)) → z ≤ t :=
    leastWitness ⟨x+w+1,by omega,.inl (by omega)⟩
  let z x := Classical.choose (ex x)
  have good (x : Nat) := Classical.choose_spec (ex x)
  have eq (x : Nat) : x+(z x-x) = z x := Nat.add_sub_of_le (Nat.le_of_lt (good x).1.1)
  refine ⟨fun x => z x-x,?_,?_,?_⟩
  · intro x l
    rw [eq]
    exact ⟨Nat.sub_pos_of_lt (good x).1.1,(good x).2 w ⟨l,.inl (Nat.le_refl _)⟩⟩
  · intro x _ y a b
    rw [eq] at b
    exact Nat.lt_of_not_ge (fun q => Nat.not_le_of_gt b ((good x).2 y ⟨a,.inr q⟩))
  intro x _
  rw [eq]
  exact fun t => (good x).1.2.resolve_left (Nat.not_le_of_gt t)

inductive Next (M : Rows) (p k : Nat) : Matrix → Prop where
  | pop (z : ∀ j, M j p = 0) : Next M p k (cols M 0 p)
  | copy (h s r : Nat) (a : Active h (fun j => M j p)) (e : dad M h p = some s)
      (picked : IsPicked M h p r) : Next M p k (output M h p s r k)

inductive Generated : Matrix → Prop where
  | apex (n : Nat) : Generated [zero,ones (n+1)]
  | move {M : Rows} {p k : Nat} {R : Matrix} : Generated (cols M 0 (p+1)) → Mountain M p → Next M p k R → Generated R

theorem Next.unique (a : Next M p k L) (b : Next M p k N) : L = N := by
  cases a with
  | pop z =>
    cases b with
    | pop => rfl
    | copy h s r d => exact False.elim (Nat.ne_of_gt d.1 (z h))
  | copy h s r d e q =>
    cases b with
    | pop z => exact False.elim (Nat.ne_of_gt d.1 (z h))
    | copy j t u f g m =>
      have eq : h = j := Nat.le_antisymm
        (Nat.le_of_not_gt (fun l => Nat.ne_of_gt d.1 (f.2 _ l)))
        (Nat.le_of_not_gt (fun l => Nat.ne_of_gt f.1 (d.2 _ l)))
      subst j
      have same := Option.some.inj (e.symm.trans g)
      subst t
      obtain ⟨a,xs,ax,ax',rfl⟩ := q
      obtain ⟨b,ys,by',by'',rfl⟩ := m
      have same := Option.some.inj (ax.symm.trans by')
      subst b
      have same := (List.cons.inj (ax'.symm.trans by'')).2
      subst ys;rfl

#print axioms allSizes
#print axioms Next.unique

theorem Next.exists (g : Mountain M p) (e : ∀ j, n ≤ j → M j p = 0) (k) :
    ∃ N, Next M p k N := by
  by_cases z : ∀ j, M j p = 0
  · exact ⟨_,.pop z⟩
  obtain ⟨h,cut,least⟩ := leastWitness (p:= fun h => ∀ j, h ≤ j → M j p = 0) ⟨_,e⟩
  cases h with
  | zero => exact False.elim (z (fun j => cut j (Nat.zero_le _)))
  | succ h =>
    have pos : 0 < M h p := by
      apply Nat.pos_of_ne_zero;intro a
      apply Nat.not_succ_le_self h
      apply least
      intro j le
      rcases Nat.eq_or_lt_of_le le with rfl|l
      · exact a
      exact cut j l
    obtain ⟨r,m⟩ := pickExists (g.canon h) pos
    obtain ⟨s,xs,d,b,c⟩ := m
    exact ⟨_,.copy h s r ⟨pos,cut⟩ d ⟨s,xs,d,b,c⟩⟩

theorem blockFirst (g : Mountain M p) (e : dad M h p = some s)
    (u : Tmp M h p s r) :
    (fun j => blockStream M h p s r j 0) =
      rootCopy h (fun j => M j p) (fun j => M j r) := by
  funext j
  have rp := (u.candidate (g.canon h) e).1
  simp only [blockStream,Nat.zero_div,Nat.zero_mod,actualColumn (g.canon h) e u,
    liveZero,and_true,delta,drop,Nat.add_zero,Nat.add_sub_of_le (Nat.le_of_lt rp),rootCopy]
  split
  next l =>
    have := insideRank (priorRows u.2 l) (memLast M j p) rp
    omega
  simp

theorem blockCopies (g : Mountain M p) (e : dad M h p = some s)
    (u : Tmp M h p s r) (i n) :
    copies h (fun j => M j p) (fun j => M j r) (cols M r (p-r))
      (cols (blockStream M h p s r) i n) := by
  classical
  have rp := (u.candidate (g.canon h) e).1
  intro x a
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp a
  let m := (i+t)%(p-r)
  refine ⟨fun j => M j (r+m),List.mem_map.mpr ⟨m,List.mem_range.mpr
    (Nat.mod_lt _ (Nat.sub_pos_of_lt rp)),rfl⟩,(i+t)/(p-r)+1,
    fun j => if Live (drop M r) j m then 1 else 0,?_⟩
  funext j
  simp only [blockStream,actualColumn (g.canon h) e u,copyCol,m,delta,
    drop,Nat.add_zero,Nat.add_sub_of_le (Nat.le_of_lt rp)]
  by_cases low : j < h
  · by_cases y : Live (drop M r) j ((i+t)%(p-r)) <;> simp [low,y]
  simp [low]

theorem Next.broad (a : Next M p k N) (g : Mountain M p) : Step (cols M 0 (p+1)) N := by
  rw [colsEnd]
  cases a with
  | pop => exact .drop _ _
  | copy h s r active e pick =>
    have u := (pickIn e pick).1
    have l := (u.candidate (g.canon h) e).1
    have split : cols M 0 p = cols M 0 r ++ cols M r (p-r) := by
      simpa only [Nat.add_sub_of_le (Nat.le_of_lt l),Nat.zero_add] using colsAdd M 0 r (p-r)
    rw [output]
    cases a : k*(p-r) with
    | zero => simp [cols];exact .drop _ _
    | succ n =>
      rw [stepCols,blockFirst g e u,split]
      have tail := blockCopies g e u 1 n
      cases expr : p-r with
      | zero => omega
      | succ b =>
        rw [expr,stepCols] at tail
        rw [stepCols]
        exact .copy _ _ _ _ _ _ active tail

theorem Generated.finite (a : Generated L) : Columns.Finite L := by
  induction a with
  | apex n => exact .apex n
  | move _ g t ih => exact .move ih (t.broad g)

#print axioms Next.exists
#print axioms Next.broad
#print axioms Generated.finite

end IHMS2.Copies
