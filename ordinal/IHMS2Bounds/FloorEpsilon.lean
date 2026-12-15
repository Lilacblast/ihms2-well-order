import IHMS2Bounds.FloorSuccessor
namespace IHMS2.Floor
open Columns Copies Spine Certificate Routes Forest Crown Spire
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

theorem plainHead (n) : Head n [zero] :=
  ⟨addZero (A:=[]) .zero,by simp,fun i v w => by simp at w;omega⟩

theorem headCut (a : Std A) (u : A ≠ []) (n) :
    ∃ V, Head n V ∧ V <+: A ∧ MatLT A (V ++ [ones n]) := by
  by_cases e : Raised n A
  · exact ⟨A,⟨a,u,e⟩,List.prefix_refl _,extend _ _ (by simp)⟩
  let P i := 0 < i ∧ i < A.length ∧ ColLT (fun j => rows A j i) (ones n)
  have f : ∃ i, P i := Classical.byContradiction (fun k => e (fun i b c h => k ⟨i,b,c,h⟩))
  obtain ⟨i,⟨v,w,h⟩,first⟩ := leastWitness f
  obtain ⟨tail,t⟩ := splitTarget w
  let V := cols (rows A) 0 i
  have l : V.length = i := colsSize _ _ _
  have p : V <+: A := ⟨_,t.symm⟩
  refine ⟨V,⟨walkStd a (trim (validStd a).choose_spec p),
    List.ne_nil_of_length_pos (by omega),?_⟩,p,?_⟩
  · intro j b c d
    have q : j < i := by omega
    change ColLT (fun k => rows (cols (rows A) 0 i) k j) _ at d
    simp only [colsRead _ q] at d
    exact Nat.not_le_of_gt q (first _ ⟨b,by omega,d⟩)
  conv => lhs;rw [t]
  exact (samePre _).mpr (.first h)

theorem between (a : Std A) (b : Head n B) (len : 1 < B.length) (l : MatLT A B) :
    ∃ V, Head n V ∧ MatLT A (V ++ [ones n]) ∧ ¬ MatLT B (V ++ [ones n]) := by
  by_cases u : A = []
  · subst A
    have z := starts b.std.domain.1
    have t := prefixLen (M:=rows [zero]) (N:=rows B) len
      (by intro i h j;obtain rfl : i = 0 := by omega
          exact (z j).symm)
    rw [rowsCols] at t
    exact ⟨[zero],plainHead _,.shorter,nextLeast (by simp) b.high t⟩
  obtain ⟨V,g,p,f⟩ := headCut a u n
  exact ⟨V,g,f,nextLeast g.ne b.high (prefixLess p l)⟩

theorem twoTip : ones 2 = tip 1 := by
  funext j
  cases j with
  | zero => rfl
  | succ j => simp only [tip,Numbered.mark,ones,Nat.succ_lt_succ_iff]

theorem twoSlot (a : Head 2 A) : Slot A 1 := by
  have v := a.tree (by decide)
  have u := (successor a).1.std
  rw [twoTip] at u
  exact ⟨u,List.length_pos_iff.mpr a.ne,by decide,v.single,fun i l b t =>
    False.elim (Nat.not_lt_of_ge (v.single i l b) t)⟩

theorem nextEpsilon (a : Head 2 A) : Eps (A ++ [ones 2]) := by
  rw [twoTip]
  exact (twoSlot a).fixed

theorem headFixed (a : Head 2 A) (len : 1 < A.length) : Eps A := by
  have u : NextTree A A := by
    refine ⟨a.tree (by decide),?_⟩
    intro B l
    obtain ⟨V,v,w,t⟩ := between l.1 a len l.2
    have x := nextEpsilon v
    have h := enumUp l.1 x.1 w
    rw [x.2] at h
    rcases (matTri _ _).resolve_left t with q|q
    · rwa [q]
    exact matTrans h q
  exact ⟨a.std,((matTri _ _).resolve_left (enumAbove a.std)).resolve_right
    ((enumSpec a.std).2.1 _ u)⟩

#print axioms between
#print axioms nextEpsilon
#print axioms headFixed
end IHMS2.Floor
