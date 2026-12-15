import IHMS2Bounds.StackWalk
namespace IHMS2.Arc
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

def Wide (V : Matrix) (t : Nat) (A : Matrix) :=
  V <+: A ∧ ∀ i, V.length ≤ i → i < A.length → t ≤ rows A 0 i

theorem wideIff {c : Col} (l : t ≤ c 0) : ¬ColLT c (liftRow t zero) := by
  rintro ⟨j,_,e⟩
  cases j with
  | zero => simp [liftRow,inc,zero] at e;omega
  | succ j => simp [liftRow,inc,zero] at e

theorem Wide.pre (g : Wide V t A) (w : V.length ≤ B.length) (e : B <+: A) :
    Wide V t B := by
  refine ⟨List.prefix_of_prefix_length_le g.1 e w,?_⟩
  intro i b l
  obtain ⟨C,rfl⟩ := e
  have h := g.2 i b (by rw [List.length_append];omega)
  simp only [preRows l] at h
  exact h

theorem Wide.long (v : V <+: A) (b : Wide V t B) (l : MatLT A B) :
    V.length < B.length := by
  apply Nat.lt_of_not_ge;intro k
  have z := b.1.eq_of_length (Nat.le_antisymm b.1.length_le k)
  exact preNoninc v (by rwa [z])

theorem Wide.least (a : V <+: A) (b : Wide V t B) (l : MatLT A B) :
    ¬MatLT B (A ++ [liftRow t zero]) := by
  rcases gap l with ⟨m,f⟩|⟨i,j,u,w,e⟩
  · obtain ⟨tail,h⟩ := splitTarget m
    rw [← equalLen f,rowsCols] at h
    rw [h,samePre]
    have d := wideIff (c:=fun j => rows B j A.length) (b.2 _ a.length_le m)
    generalize (fun j => rows B j A.length) = c at d ⊢
    intro r
    cases r with
    | first e => exact d e
    | rest s => cases s
  have d : First (rows (A ++ [liftRow t zero])) (rows B) i j :=
    ⟨fun x k j => (preRows (Nat.lt_trans k u) _ j).trans (e.1 x k j),
     fun r q => (preRows u _ r).trans (e.2.1 r q),by rw [preRows u];exact e.2.2⟩
  have h := firstAt d (a:=(A++[liftRow t zero]).length) (by simp;omega) w
  rw [rowsCols,rowsCols] at h
  exact matAsym h

theorem wideStream (g : Mountain M p) (act : Active h (fun j => M j p))
    (e : dad M h p = some s) (pick : IsPicked M h p r)
    (q : t ≤ M 0 p) (ne : (fun j => M j p) ≠ liftRow t zero) (i) :
    t ≤ blockStream M h p s r 0 i := by
  have f := (pickIn e pick).1
  have w := (f.candidate (g.canon _) e).1
  have b : r ∈ path M 1 p := by
    rcases Nat.eq_zero_or_pos h with rfl|v
    · rw [zeroPick (g.canon _) e pick];exact (dadPath e).1
    exact priorRows f.2 v
  have u : t ≤ getBx M h p s r (i/(p-r)+1) 0 0 := by
    rcases Nat.eq_zero_or_pos h with rfl|pos
    · have gt : t < M 0 p := by
        apply Nat.lt_of_le_of_ne q
        intro eq
        apply ne
        funext j
        cases j with
        | zero => exact eq.symm.trans (Nat.zero_add _).symm
        | succ j => exact act.2 _ (by omega)
      have d := zeroDelta (g.canon _) e f
      rw [actualColumn (g.canon _) e f]
      simp [drop];omega
    exact Nat.le_trans q (rootField g e f pos _)
  simp only [blockStream]
  rcases Nat.eq_zero_or_pos (i%(p-r)) with v|v
  · simp only [v];exact u
  exact Nat.le_trans u (Nat.le_of_lt
    (higherCopies g e f b (Nat.mod_lt _ (Nat.sub_pos_of_lt w)) v _))

#print axioms wideStream
end IHMS2.Arc
