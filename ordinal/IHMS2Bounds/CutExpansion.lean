import IHMS2Bounds.PivotRank
import IHMS2Bounds.AllBarriers
namespace IHMS2.Routes
open Columns Copies Certificate
variable {M N : Rows} {A B C D E L R S T U V X Y Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
theorem aboveSplit (u : ¬MatLT A T) : T <+: A ∨ ∃ p, Pivot T A p := by
  rcases (matTri A T).resolve_left u with e|e
  · rw [e];exact .inl (List.prefix_refl _)
  rcases gap e with ⟨l,s⟩|⟨i,j,t,a,f⟩
  · have h := colsAdd (rows A) 0 T.length (A.length-T.length)
    rw [Nat.add_sub_of_le (Nat.le_of_lt l),rowsCols,← equalLen s,rowsCols] at h
    exact .inl ⟨_,h.symm⟩
  exact .inr ⟨i,t,a,j,f⟩

theorem prefixLess (p : A <+: B) (l : MatLT B T) : MatLT A T := by
  rcases Nat.lt_or_eq_of_le p.length_le with t|t
  · obtain ⟨R,rfl⟩ := p
    have v := prefixLen (M:=rows A) (N:=rows (A++R)) t
      (fun i e j => by simp only [rows,List.getElem?_append_left e])
    rw [rowsCols,rowsCols] at v
    exact matTrans v l
  rwa [p.eq_of_length t]

theorem fullFailure (g : Valid n A) (l : MatLT T A) (f : Public.FS (some A) k (some B))
    (u : T.length ≤ B.length) (t : MatLT B T) : Barrier T A := by
  refine ⟨g.mountain,⟨n,g.bound⟩,l,?_⟩
  intro j S z
  rcases Nat.lt_or_ge j k with c|c
  · exact prefixLess (FS.nested z f (Nat.le_of_lt c)) t
  obtain ⟨D,rfl⟩ := FS.nested f z c
  exact Public.appendLess t u D

theorem Pivot.cut (a : Pivot T A p) : Pivot T (A.take (p+1)) p := by
  have z (x) (l : x < p+1) (j) : rows (A.take (p+1)) j x = rows A j x := by
    simp only [rows,List.getElem?_take_of_lt l]
  obtain ⟨j,u,v,b⟩ := a.change
  have := a.source
  exact ⟨a.target,by rw [List.length_take];omega,
    j,fun i q d => (u i q d).trans (z i (by omega) d).symm,
      fun i q => (v i q).trans (z p (by omega) i).symm,by rw [z p (by omega)];exact b⟩

theorem Pivot.higher (a : Pivot T A p) : MatLT T A := by
  obtain ⟨j,f⟩ := a.change
  have l := firstAt f a.target a.source
  rwa [rowsCols,rowsCols] at l

theorem Pivot.extend (g : Valid n A) (a : Pivot T A p) (l : A.length = p+1) :
    ∃ k B, k ≤ T.length-p ∧ Public.FS (some A) k (some B) ∧
      T.length ≤ B.length ∧ B.length < T.length+p := by
  obtain ⟨j,_,_,v⟩ := a.change
  obtain ⟨R,f⟩ := g.step l 1
  have u := a.target
  have z := a.source
  cases f with
  | zero => simp at l
  | @expand _ q _ _ e t =>
    obtain rfl : q = p := Nat.succ.inj (e.symm.trans l)
    cases t with
    | pop r => rw [r] at v;omega
    | copy h s r act d pick =>
      have rp := ((pickIn d pick).1.candidate ((g.mountain _ z).canon h) d).1
      obtain ⟨c,b,w⟩ := budgetSize rp u
      exact ⟨_,_,c,.expand l (.copy h s r act d pick),
        by simp only [output,List.length_append,colsSize];omega⟩

theorem Pivot.next (a : Pivot T A p) (g : Valid n A) (l : A.length = p+1)
    (f : Public.FS (some A) k (some B)) (b : T.length ≤ B.length) (q : Pivot T B i) :
    score T.length n i B < score T.length n p A := by
  have m : Move A B := ⟨List.length_pos_iff.mp (by omega),k,f⟩
  have e : SameUntil (rows A) (rows B) p := by
    cases f with
    | zero => simp at l
    | expand t z => rw [show p = _ from Nat.succ.inj (l.symm.trans t)];exact z.prefix.1
  apply a.forward q g (m.valid g).mountain e
  have t := a.target
  rcases gap (m.strict g.mountain) with ⟨h,_⟩|⟨x,j,_,u,_,v,s⟩
  · omega
  have xp : x = p := by
    rcases Nat.lt_or_ge x p with d|d
    · rw [e x d j] at s;omega
    omega
  subst x;exact ⟨j,v,s⟩

#print axioms aboveSplit
#print axioms fullFailure
#print axioms Pivot.cut
#print axioms Pivot.extend
#print axioms Pivot.next
end IHMS2.Routes
