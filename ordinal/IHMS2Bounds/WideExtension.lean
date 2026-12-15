import IHMS2Bounds.WideBound
namespace IHMS2.Arc
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem Wide.raisedOutput (a : Wide V t A)
    (b : Std A) (len : A.length = p+1) (w : V.length ≤ p)
    (act : Active h (fun j => rows A j p)) (e : dad (rows A) h p = some s)
    (f : IsPicked (rows A) h p r) (ne : (fun j => rows A j p) ≠ liftRow t zero) (k) :
    Wide V t (Copies.output (rows A) h p s r k) := by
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
  exact wideStream (b.domain.1 p (by omega)) act e f
    (a.2 p w (by omega)) ne u

theorem wideExists (g : Std T) (high : Wide V t T) (pos : 0 < t)
    (a : Std A) (b : Wide V t A) (u : MatLT A T) :
    Std (A ++ [liftRow t zero]) := by
  obtain ⟨R,⟨s,f,l⟩,v⟩ := minStd (P:=fun X => Std X ∧ Wide V t X ∧ MatLT A X)
    (fun _ b => b.1) ⟨_,g,high,u⟩
  obtain ⟨p,C,len,x⟩ := splitUpper l s A.length
  have w := f.long b.1 l
  have vp : V.length ≤ p := by omega
  have q := s.domain.1 p (by omega)
  obtain ⟨m,y,z⟩ := prior s len
  have h := f.pre (by rw [colsSize];exact vp) z
  have bad : ¬MatLT A (cols (rows R) 0 p) := fun e => v _ ⟨m,h,e⟩ y
  have endCol : (fun j => rows R j p) = liftRow t zero := by
    cases x with
    | pop off =>
      have u : t ≤ rows R 0 p := f.2 p vp (by omega)
      rw [off] at u;omega
    | copy j u r act e pick =>
      apply Classical.byContradiction;intro n
      have step := Public.FS.expand len (.copy j u r act e pick (k:=A.length))
      have more : MatLT A (output (rows R) j p u r A.length) :=
        step.beyond a l s.domain.1 (stdBounded s) ⟨_,len,j,act.1⟩ (Nat.le_refl _)
      have less := (Next.copy j u r act e pick (k:=A.length)).less q
      rw [colsOfLength len] at less
      exact v _ ⟨.move s step,f.raisedOutput s len vp act e pick n _,more⟩ less
  have eq := colsOfLength len
  rw [colsEnd,endCol] at eq
  have k : A = cols (rows R) 0 p := by
    rcases (matTri _ _).resolve_left bad with r|r
    · exact r
    exact False.elim (b.least h.1 r (by rwa [eq]))
  rw [← k] at eq
  rw [eq];exact s

#print axioms wideExists
end IHMS2.Arc
