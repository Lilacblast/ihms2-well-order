import IHMS2Bounds.LeastAbove
namespace IHMS2.Forest
open Columns Copies Spine Certificate Routes
variable {M N : Rows} {A B C D E L R S T U V X Y Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

theorem apexSingle (n : Nat) : Single [zero,ones (n+1)] := by
  intro i h l
  simp only [List.length_cons,List.length_nil] at l
  have t : i = 1 := by omega
  subst i;simp [rows,ones]

theorem prior (g : Std R) (l : R.length = p+1) :
    Std (cols (rows R) 0 p) ∧ MatLT (cols (rows R) 0 p) R ∧ cols (rows R) 0 p <+: R := by
  have q := g.domain.1 p (by omega)
  obtain ⟨n,b⟩ := stdBounded g
  obtain ⟨B,f⟩ := Next.exists (n:=n) q (fun j t => atRow b (by omega) t) 0
  have t := f.less q
  rw [colsOfLength l,eraseLast f] at t
  have eq := colsOfLength l
  rw [colsEnd] at eq
  exact ⟨(eraseLast f) ▸ Public.Standard.move g (.expand l f),t,⟨_,eq⟩⟩

theorem treeNext (a : Tree A) :
    Tree (A ++ [ones 1]) ∧
    (∀ k, Public.FS (some (A ++ [ones 1])) k (some (power A (k+1)))) ∧
    ∀ B, Tree B → MatLT A B → ¬MatLT B (A ++ [ones 1]) := by
  obtain ⟨R,g,u,l,v⟩ := finiteLeast Single apexSingle a.std
  obtain ⟨p,B,len,x⟩ := splitUpper l g A.length
  have q := g.domain.1 p (by omega)
  have step := Public.FS.expand len x
  have y := x.less q
  rw [colsOfLength len] at y
  obtain ⟨std,lt,pr⟩ := prior g len
  have no := v _ std (u.pre pr) lt
  cases x with
  | pop z =>
    rcases Nat.eq_zero_or_pos p with m|m
    · subst p
      have e := colsOfLength len
      rw [colsEnd] at e
      have r : (fun j => rows R j 0) = zero := funext z
      rw [r] at e
      rw [← e] at l
      cases A with
      | nil => exact False.elim (a.ne rfl)
      | cons c cs =>
        have c0 : c = zero := funext (starts a.std.domain.1)
        subst c
        cases l with
        | rest t => cases t
        | first t => obtain ⟨j,_,h⟩ := t;exact False.elim (Nat.lt_irrefl _ h)
    exact False.elim (Nat.ne_of_gt (u p m (by omega)) (z 0))
  | copy h s r act d f =>
    have b : MatLT A (output (rows R) h p s r A.length) :=
      step.beyond a.std l g.domain.1 (stdBounded g) ⟨_,len,h,act.1⟩ (Nat.le_refl _)
    have e : h = 0 ∧ s = 0 := by
      by_cases t : h ≠ 0 ∨ s ≠ 0
      · have j := copySingle q d f (fun i z w => u _ z (by omega)) t A.length
        exact False.elim (v _ (.move g step) j y b)
      exact ⟨Classical.byContradiction (fun z => t (.inl z)),
        Classical.byContradiction (fun z => t (.inr z))⟩
    obtain ⟨rfl,rfl⟩ := e
    obtain rfl := zeroPick (q.canon _) d f
    have t : cols (rows R) 0 p = A := by
      rcases (matTri A _).resolve_left no with l|l
      · exact l.symm
      have n : cols (rows R) 0 p ≠ [] :=
        List.ne_nil_of_length_pos (by rw [colsSize];exact (dadPath d).2)
      have z : rows (power (cols (rows R) 0 p) A.length) 0 0 = 0 := by
        cases A.length with
        | zero => rfl
        | succ n' =>
          rw [powerSucc,preRows (List.length_pos_iff.mpr n),starts std.domain.1]
      rw [wholeBlock q d,powerSucc] at b
      exact False.elim (matAsym b (by simpa using attachLess l n a.single z []))
    have c : (fun j => rows R j p) = ones 1 := by
      funext j
      cases j with
      | zero =>
        have r := zeroDelta (q.canon _) d (ordinaryRoot d).1
        rw [starts g.domain.1] at r;exact r
      | succ j => simpa [ones] using act.2 (j+1) (Nat.succ_pos j)
    have eq := colsOfLength len
    rw [colsEnd,t,c] at eq
    rw [eq]
    refine ⟨⟨g,fun z => by rw [z] at len;simp at len,u⟩,?_,fun B j m o => v _ j.std j.single o m⟩
    intro k
    rw [← t,← wholeBlock q d]
    exact .expand len (.copy 0 0 0 act d f)

theorem Tree.powerStd (a : Tree A) (k) : Std (power A k) := by
  cases k with
  | zero => exact .zero
  | succ k => exact .move (treeNext a).1.std ((treeNext a).2.1 k)

#print axioms prior
#print axioms treeNext
#print axioms Tree.powerStd
end IHMS2.Forest
