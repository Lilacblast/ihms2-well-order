import IHMS2Bounds.ForestWords
namespace IHMS2.Forest
open Columns Copies Spine Certificate Routes
variable {M N : Rows} {A B C D E L R S T U V X Y Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {xs ys : List Matrix}

def Form (A : Matrix) := ∃ xs, Trees xs ∧ Sorted xs ∧ xs.flatten = A

theorem formSingle (b : Std A) (g : Single A) :
    ∃ xs, Trees xs ∧ Sorted xs ∧ xs.flatten = A ∧ ∀ B, B ∈ xs → B = A := by
  by_cases n : A = []
  · subst A;exact ⟨[],by simp [Trees],by simp [Sorted],rfl,by simp⟩
  exact ⟨[A],by simpa [Trees] using (show Tree A from ⟨b,n,g⟩),
    List.pairwise_singleton _ _,by simp,by simp⟩

theorem splitTree (a : Tree A) (v : Public.FS (some A) k (some R)) :
    ∃ xs, Trees xs ∧ Sorted xs ∧ xs.flatten = R ∧ ∀ B, B ∈ xs → MatLT B A := by
  have std : Std R := .move a.std v
  have l := Move.strict ⟨a.ne,k,v⟩ a.std.domain.1
  have done (q : Single R) :
      ∃ xs, Trees xs ∧ Sorted xs ∧ xs.flatten = R ∧ ∀ B, B ∈ xs → MatLT B A := by
    obtain ⟨xs,t,o,w,f⟩ := formSingle std q
    exact ⟨xs,t,o,w,fun _ m => by rwa [f _ m]⟩
  cases v with
  | zero => exact False.elim (a.ne rfl)
  | @expand _ p _ _ len v =>
    have g := a.std.domain.1 p (by omega)
    obtain ⟨u,e,f⟩ := prior a.std len
    cases v with
    | pop => exact done (a.single.pre f)
    | copy h s r act d pick =>
      by_cases z : h ≠ 0 ∨ s ≠ 0
      · exact done (copySingle g d pick (fun _ x y => a.single _ x (by omega)) z k)
      have h0 : h = 0 := Classical.byContradiction (fun w => z (.inl w))
      have s0 : s = 0 := Classical.byContradiction (fun w => z (.inr w))
      subst h s
      obtain rfl := zeroPick (g.canon _) d pick
      let B := cols (rows A) 0 p
      have t : Tree B :=
        ⟨u,List.ne_nil_of_length_pos (by rw [show B.length = p from colsSize _ _ _]
                                         exact (dadPath d).2),a.single.pre f⟩
      refine ⟨List.replicate (k+1) B,?_,List.pairwise_replicate.mpr (.inr matIrrefl),
        (wholeBlock g d k).symm,?_⟩
      · intro C m;rwa [(List.mem_replicate.mp m).2]
      intro C m;rw [(List.mem_replicate.mp m).2];exact e

theorem extendForm (a : Trees (xs ++ [A])) (o : Sorted (xs ++ [A]))
    (f : Public.FS (some (xs.flatten ++ A)) k (some R)) : Form R := by
  have last : Tree A := a _ (by simp)
  obtain ⟨p,l⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (List.length_pos_iff.mpr last.ne))
  obtain ⟨C,c⟩ := (validStd last.std).choose_spec.step l k
  have h := assemble a o
  simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil] at h
  have e := Option.some.inj (f.unique (prefixFS h.domain.1 last.std.domain.1 last.ne c))
  obtain ⟨ys,v,w,q,z⟩ := splitTree last c
  obtain ⟨r,_,b⟩ := List.pairwise_append.mp o
  refine ⟨xs ++ ys,?_,List.pairwise_append.mpr ⟨r,w,?_⟩,?_⟩
  · intro B t
    rcases List.mem_append.mp t with d|d
    · exact a B (List.mem_append_left _ d)
    exact v B d
  · intro B x D y bad
    exact b B x A List.mem_cons_self (matTrans bad (z D y))
  rw [List.flatten_append,q,e]

theorem stepForm (a : Form A) (v : Public.FS (some A) k (some R)) : Form R := by
  obtain ⟨xs,t,u,rfl⟩ := a
  rcases List.eq_nil_or_concat xs with rfl|⟨xs,B,rfl⟩
  · rw [Option.some.inj (v.unique (.zero k))];exact ⟨[],t,u,rfl⟩
  rw [List.concat_eq_append] at t u v
  simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil] at v
  exact extendForm t u v

theorem factor (a : Std A) : Form A := by
  induction Public.standardIff.mp a with
  | apex n =>
    obtain ⟨xs,t,q,e,_⟩ := formSingle (Public.topSharp n).1 (apexSingle n)
    exact ⟨xs,t,q,e⟩
  | @move M p k R g u f ih =>
    exact stepForm (ih (Public.standardIff.mpr g))
      (.expand (colsSize _ _ _) (f.transfer u (colsPrefix _ _)))

theorem standardForm : Std A ↔ Form A := by
  refine ⟨factor,?_⟩
  rintro ⟨xs,a,t,rfl⟩;exact assemble a t

#print axioms splitTree
#print axioms stepForm
#print axioms factor
#print axioms standardForm
end IHMS2.Forest
