import IHMS2Bounds.TipCopies
namespace IHMS2.Ledge
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem After.visible (a : After V t A) (g : Hinge V (t+1)) (pos : 0 < t)
    (b : Std A) (l : i < A.length) (w : V.length ≤ p)
    (e : rows A 0 i = t) (vis : Visible (rows A) p i) : 0 < rows A 1 i := by
  rcases Nat.lt_or_ge i V.length with q|q
  · have u : 0 < i := by
      apply Nat.pos_of_ne_zero;intro z
      subst i;rw [starts b.domain.1] at e;omega
    obtain ⟨D,rfl⟩ := a.1
    rw [preRows q] at e ⊢
    apply g.mid _ u q (by omega)
    intro x xs xl
    have h := vis x xs (by omega)
    rwa [preRows q,preRows xl] at h
  exact (a.2 i q l).2 e

theorem After.middle (a : After V t A) (g : Slot V (t+1)) (pos : 0 < t)
    (b : Std A) (l : i < A.length) (e : rows A 0 i = t) : 0 < rows A 1 i := by
  rcases Nat.lt_or_ge i V.length with q|q
  · have u : 0 < i := by
      apply Nat.pos_of_ne_zero;intro z
      subst i;rw [starts b.domain.1] at e;omega
    obtain ⟨D,rfl⟩ := a.1
    rw [preRows q] at e ⊢
    exact g.mid _ u q (by omega)
  exact (a.2 i q l).2 e

theorem After.raisedOutput (a : After V t A) (g : Hinge V (t+1)) (pos : 0 < t)
    (b : Std A) (len : A.length = p+1) (w : V.length ≤ p)
    (act : Active h (fun j => rows A j p)) (e : dad (rows A) h p = some s)
    (f : IsPicked (rows A) h p r) (ne : (fun j => rows A j p) ≠ tip t) (k) :
    After V t (Copies.output (rows A) h p s r k) := by
  have pr := (prior b len).2.2
  have m := a.pre (by rw [colsSize];exact w) pr
  refine ⟨m.1.trans (List.prefix_append _ _),?_⟩
  intro i x l
  simp only [Copies.output,List.length_append,colsSize] at l
  rw [Copies.output]
  rcases Nat.lt_or_ge i p with y|y
  · simp only [preRows (show i < (cols (rows A) 0 p).length by simpa),colsRead _ y]
    exact a.2 i x (by omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le y
  have z (j) := postRows (cols (rows A) 0 p)
    (cols (blockStream (rows A) h p s r) 0 (k*(p-r))) j u
  simp only [colsSize,colsRead _ (by omega : u < k*(p-r))] at z
  simp only [z]
  exact visibleStream (b.domain.1 p (by omega)) act e f
    (fun _ l => a.visible g pos b (by omega) w) (a.2 p w (by omega)) ne u

theorem After.output (a : After V t A) (g : Slot V (t+1)) (pos : 0 < t)
    (b : Std A) (len : A.length = p+1) (w : V.length ≤ p)
    (act : Active h (fun j => rows A j p)) (e : dad (rows A) h p = some s)
    (f : IsPicked (rows A) h p r) (ne : (fun j => rows A j p) ≠ tip t) (k) :
    After V t (Copies.output (rows A) h p s r k) :=
  a.raisedOutput g.hinge pos b len w act e f ne k

theorem hingeExists (g : Hinge V (t+1)) (pos : 0 < t)
    (a : Std A) (b : After V t A) (u : MatLT A (apex V (t+1))) :
    Std (apex A t) := by
  have high : After V t (apex V (t+1)) := by
    refine ⟨List.prefix_append _ _,?_⟩
    intro i l w
    rw [apexLen] at w
    obtain rfl : i = V.length := by omega
    exact High.more (show t < rows (apex V (t+1)) 0 V.length by
      rw [apexTip];exact Nat.lt_succ_self _)
  obtain ⟨R,⟨s,f,l⟩,v⟩ := minStd (P:=fun X => Std X ∧ After V t X ∧ MatLT A X)
    (fun _ b => b.1) ⟨_,g.top,high,u⟩
  obtain ⟨p,C,len,x⟩ := splitUpper l s A.length
  have w := f.long b.1 l
  have vp : V.length ≤ p := by omega
  have q := s.domain.1 p (by omega)
  obtain ⟨m,y,z⟩ := prior s len
  have h := f.pre (by rw [colsSize];exact vp) z
  have bad : ¬MatLT A (cols (rows R) 0 p) := fun e => v _ ⟨m,h,e⟩ y
  have endCol : (fun j => rows R j p) = tip t := by
    cases x with
    | pop off =>
      have u : t ≤ rows R 0 p := (f.2 p vp (by omega)).1
      rw [off] at u;omega
    | copy j u r act e pick =>
      apply Classical.byContradiction;intro n
      have step := Public.FS.expand len (.copy j u r act e pick (k:=A.length))
      have more : MatLT A (output (rows R) j p u r A.length) :=
        step.beyond a l s.domain.1 (stdBounded s) ⟨_,len,j,act.1⟩ (Nat.le_refl _)
      have less := (Next.copy j u r act e pick (k:=A.length)).less q
      rw [colsOfLength len] at less
      exact v _ ⟨.move s step,f.raisedOutput g pos s len vp act e pick n _,more⟩ less
  have eq := colsOfLength len
  rw [colsEnd,endCol] at eq
  have k : A = cols (rows R) 0 p := by
    rcases (matTri _ _).resolve_left bad with r|r
    · exact r
    exact False.elim (b.least h.1 r (by rwa [eq]))
  rw [← k] at eq
  unfold apex;rw [eq];exact s

theorem tipExists (g : Slot V (t+1)) (pos : 0 < t)
    (a : Std A) (b : After V t A) (u : MatLT A (apex V (t+1))) :
    Std (apex A t) :=
  hingeExists g.hinge pos a b u

#print axioms tipExists
end IHMS2.Ledge
