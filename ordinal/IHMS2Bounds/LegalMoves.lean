import IHMS2Bounds.ArrayLimits
namespace IHMS2.Routes
open Columns Copies Certificate
variable {M N : Rows} {A B C D E L R S T U V X Y Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
/-- The domain includes nonstandard sources. A common row bound is local to one descent. -/
structure Valid (n : Nat) (L : Matrix) : Prop where
  mountain : Legal L
  bound : Below n L

def Move (L R : Matrix) : Prop := L ≠ [] ∧ ∃ k, Public.FS (some L) k (some R)

theorem Valid.pre (g : Valid n L) (l : R <+: L) : Valid n R := by
  refine ⟨?_,fun c h => g.bound c (l.subset h)⟩
  have same : SameUntil (rows R) (rows L) R.length := by
    rintro i a j
    obtain ⟨z,rfl⟩ := l
    simp only [rows,List.getElem?_append_left a]
  exact fun i f => same.flip.legal f (g.mountain _ (Nat.lt_of_lt_of_le f l.length_le))

theorem Valid.step (g : Valid n L) (l : L.length = p+1) (k) :
    ∃ R, Public.FS (some L) k (some R) := by
  obtain ⟨R,f⟩ := Next.exists (n:=n) (g.mountain p (by omega))
    (fun j b => atRow g.bound (by omega) b) k
  exact ⟨_,.expand l f⟩

theorem Valid.fits (g : Valid n L) (l : L.length = p+1) :
    Engine.Fits (rows L) (p+1) n := fun _ h _ t => atRow g.bound (by omega) t

theorem Move.strict (f : Move L R) (g : Legal L) : MatLT R L := by
  obtain ⟨ne,k,t⟩ := f
  cases t with
  | zero => contradiction
  | @expand _ p _ _ e z =>
    have b := z.less (g p (by omega))
    rwa [colsOfLength e] at b

theorem Move.valid (f : Move L R) (g : Valid n L) : Valid n R := by
  obtain ⟨ne,k,t⟩ := f
  cases t with
  | zero => contradiction
  | @expand _ p _ _ l z =>
    have a := g.mountain p (by omega)
    obtain ⟨q,b⟩ := Engine.expandCorrect (g.fits l) a k
    refine ⟨?_,(z.unique q).symm ▸ b⟩
    cases z with
    | pop => exact legalCols (fun _ u => a.shorter (by omega))
    | copy h s r act d pick => exact copyLegal a act d pick

theorem Move.keeps (f : Move L R) (l : A <+: L) (ne : A ≠ L) : A <+: R := by
  have lt : A.length < L.length := Nat.lt_of_not_ge (fun e => ne (l.eq_of_length_le e))
  obtain ⟨t,k,u⟩ := f
  cases u with
  | zero => contradiction
  | @expand _ p _ _ e z =>
    have a : cols (rows L) 0 p <+: L := by
      have v := colsOfLength e
      rw [colsEnd] at v
      exact ⟨_,v⟩
    have b : A <+: cols (rows L) 0 p := by
      rcases List.prefix_or_prefix_of_prefix l a with x|x
      · exact x
      rw [x.eq_of_length_le (by simp;omega)]
      exact List.prefix_refl _
    cases z with
    | pop => exact b
    | copy => exact b.trans (List.prefix_append _ _)

theorem FS.nested (u : Public.FS (some L) i (some A)) (v : Public.FS (some L) j (some B))
    (ij : i ≤ j) : A <+: B := by
  cases u with
  | zero => rw [Option.some.inj (v.unique (.zero j))];exact List.prefix_refl _
  | @expand _ p _ _ e z =>
    cases z with
    | pop q =>
      rw [Option.some.inj (v.unique (.expand e (.pop q)))];exact List.prefix_refl _
    | copy h s r act d pick =>
      rw [Option.some.inj (v.unique (.expand e (.copy _ _ _ act d pick)))]
      obtain ⟨D,a⟩ := Public.outputExtend ij (rows L) h p s r
      exact ⟨D,a.symm⟩

theorem popLast (g : Valid n L) (l : L.length = p+1) :
    Public.FS (some L) 0 (some (L.take p)) := by
  obtain ⟨R,f⟩ := g.step l 0
  have ne : L ≠ [] := by intro e;rw [e] at l;simp at l
  have m : Move L R := ⟨ne,0,f⟩
  have v : L.take p <+: R := m.keeps (List.take_prefix _ _) (fun b => by
    have := congrArg List.length b;simp at this;omega)
  suffices eq : L.take p = R by rwa [eq]
  apply v.eq_of_length_le
  cases f with
  | zero => contradiction
  | expand len z => rw [eraseLast z,colsSize,List.length_take];omega

#print axioms Valid.pre
#print axioms Move.strict
#print axioms Move.valid
#print axioms Move.keeps
#print axioms FS.nested
#print axioms popLast
end IHMS2.Routes
