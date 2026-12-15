import IHMS2Bounds.FloorCopies
namespace IHMS2.Floor
open Columns Copies Spine Certificate Routes Forest Crown Spire
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

theorem headAbove (a : Std A) (n) : ∃ B, Head n B ∧ MatLT A B := by
  obtain ⟨k,t⟩ := stdBounded a
  have b : Below (k+n) A := fun c m j v => t c m j (by omega)
  exact ⟨_,⟨(Public.topSharp (k+n)).1,by simp,firstStep (by omega)⟩,topAbove a.domain.1 b⟩

theorem oneNotAbove (u : A ≠ []) (b : Std B) (l : MatLT A B) :
    1 < B.length := by
  apply Nat.lt_of_not_ge;intro h
  have v := List.length_pos_iff.mpr u
  rcases gap l with ⟨p,_⟩|⟨i,j,_,s,d⟩
  · omega
  obtain rfl : i = 0 := by omega
  have e := d.2.2
  rw [starts b.domain.1] at e;omega

theorem successor (a : Head n A) :
    Head n (A ++ [ones n]) ∧ ∀ B, Head n B → MatLT A B → ¬ MatLT B (A ++ [ones n]) := by
  obtain ⟨R,⟨g,l⟩,v⟩ := minStd (P:=fun X => Head n X ∧ MatLT A X) (fun _ b => b.1.std)
    (headAbove a.std n)
  obtain ⟨p,C,len,f⟩ := splitUpper l g.std A.length
  have c := oneNotAbove a.ne g.std l
  have m := g.std.domain.1 p (by omega)
  obtain ⟨s,t,u⟩ := prior g.std len
  have ne : cols (rows R) 0 p ≠ [] := List.ne_nil_of_length_pos (by rw [colsSize];omega)
  have low := g.high.pre u
  have q : ¬MatLT A (cols (rows R) 0 p) := fun e => v _ ⟨⟨s,ne,low⟩,e⟩ t
  have edge : (fun j => rows R j p) = ones n := by
    cases f with
    | pop z =>
      apply Classical.byContradiction;intro h
      have xp := g.high p (by omega) (by omega)
      rcases (colTri _ _).resolve_left xp with e|⟨j,_,r⟩
      · contradiction
      exact Nat.not_lt_zero _ (by simpa only [z] using r)
    | copy h x r act dad pick =>
      apply Classical.byContradiction;intro e
      have step := Public.FS.expand len (.copy h x r act dad pick (k:=A.length))
      have more : MatLT A (output (rows R) h p x r A.length) :=
        step.beyond a.std l g.std.domain.1 (stdBounded g.std) ⟨_,len,h,act.1⟩ (Nat.le_refl _)
      have less := (Next.copy h x r act dad pick (k:=A.length)).less m
      rw [colsOfLength len] at less
      have w := outputFloor g.std len g.high act dad pick e A.length
      have non : output (rows R) h p x r A.length ≠ [] := by
        intro z;rw [z] at more;cases more
      exact v _ ⟨⟨.move g.std step,non,w⟩,more⟩ less
  have eq := colsOfLength len
  rw [colsEnd,edge] at eq
  have z : A = cols (rows R) 0 p := by
    rcases (matTri _ _).resolve_left q with h|h
    · exact h
    exact False.elim (nextLeast ne a.high h (by rwa [eq]))
  rw [← z] at eq
  rw [eq]
  exact ⟨g,fun B b lt => v _ ⟨b,lt⟩⟩

#print axioms successor
end IHMS2.Floor
