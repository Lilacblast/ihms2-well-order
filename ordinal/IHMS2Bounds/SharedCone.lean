import IHMS2Bounds.LegalMoves
namespace IHMS2.Routes
open Columns Copies Certificate
variable {M N : Rows} {A B C D E L R S T U V X Y Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
inductive Walk : Matrix → Nat → Matrix → Prop where
  | stay (A : Matrix) : Walk A 0 A
  | go {A B C : Matrix} {k : Nat} : Move A B → Walk B k C → Walk A (k+1) C

def Reaches (A B : Matrix) : Prop := ∃ k, Walk A k B

theorem Walk.concat (a : Walk A i B) (b : Walk B j C) : Walk A (i+j) C := by
  induction a with
  | stay => simpa using b
  | go t _ ih =>
    rw [Nat.succ_add]
    exact .go t (ih b)

theorem Walk.valid (a : Walk A i B) (g : Valid n A) : Valid n B := by
  induction a with
  | stay => exact g
  | go t _ ih => exact ih (t.valid g)

theorem Walk.lower (a : Walk A i B) (g : Valid n A) : B = A ∨ MatLT B A := by
  induction a with
  | stay => exact .inl rfl
  | go t _ ih =>
    right
    have v := t.strict g.mountain
    rcases ih (t.valid g) with e|e
    · rwa [e]
    exact matTrans e v

theorem Walk.pinned (a : Walk A i B) (l : C <+: A) :
    C <+: B ∨ ∃ j, j ≤ i ∧ Walk C j B := by
  induction a with
  | stay => exact .inl l
  | @go X Y Z k t a ih =>
    by_cases e : C = X
    · subst X;exact .inr ⟨_,Nat.le_refl _,.go t a⟩
    rcases ih (t.keeps l e) with l|⟨j,b,z⟩
    · exact .inl l
    exact .inr ⟨j,by omega,z⟩

theorem trim (g : Valid n A) (l : B <+: A) : Walk A (A.length-B.length) B := by
  generalize e : A.length-B.length = d
  induction d generalizing A with
  | zero =>
    rw [l.eq_of_length_le (by omega)]
    exact .stay _
  | succ d ih =>
    obtain ⟨p,m⟩ := Nat.exists_eq_succ_of_ne_zero (show A.length ≠ 0 by omega)
    refine .go (B:=A.take p) ⟨?_,0,popLast g m⟩ ?_
    · intro u;subst A;simp at m
    exact ih (g.pre (List.take_prefix _ _)) (List.prefix_take_iff.mpr ⟨l,by omega⟩)
      (by rw [List.length_take];omega)

theorem Reaches.same (A) : Reaches A A := ⟨_,.stay A⟩

theorem Reaches.join (a : Reaches A B) (b : Reaches B C) : Reaches A C := by
  obtain ⟨_,u⟩ := a;obtain ⟨_,v⟩ := b
  exact ⟨_,u.concat v⟩

theorem Reaches.noninc (a : Reaches A B) (g : Valid n A) : ¬MatLT A B := by
  rcases a.choose_spec.lower g with e|e
  · rw [e];exact matIrrefl
  exact matAsym e

theorem compareWalk (g : Valid n A) (u : Walk A i B) (v : Walk A j C) :
    Reaches B C ∨ Reaches C B := by
  generalize e : i+j = d
  induction d using Nat.strongRecOn generalizing A i j with
  | ind d ih =>
    cases u with
    | stay => exact .inl ⟨_,v⟩
    | @go _ X _ k t a =>
      cases v with
      | stay => exact .inr ⟨_,.go t a⟩
      | @go _ Y _ l q b =>
        have alt : X <+: Y ∨ Y <+: X := by
          obtain ⟨_,i,f⟩ := t
          obtain ⟨_,j,s⟩ := q
          rcases Nat.lt_or_ge i j with h|h
          · exact .inl (FS.nested f s (Nat.le_of_lt h))
          exact .inr (FS.nested s f h)
        rcases alt with h|h
        · rcases b.pinned h with z|⟨m,r,b'⟩
          · exact .inr ⟨_,(trim (b.valid (q.valid g)) z).concat a⟩
          exact ih (k+m) (by omega) (t.valid g) a b' rfl
        rcases a.pinned h with z|⟨m,r,a'⟩
        · exact .inl ⟨_,(trim (a.valid (t.valid g)) z).concat b⟩
        exact ih (m+l) (by omega) (q.valid g) a' b rfl

theorem shared (g : Valid n A) (u : Reaches A B) (v : Reaches A C) :
    Reaches B C ↔ ¬ MatLT B C := by
  refine ⟨fun r => r.noninc (u.choose_spec.valid g),fun l => ?_⟩
  rcases compareWalk g u.choose_spec v.choose_spec with e|e
  · exact e
  rcases e.choose_spec.lower (v.choose_spec.valid g) with t|t
  · rw [t];exact .same _
  exact False.elim (l t)

#print axioms Walk.pinned
#print axioms trim
#print axioms compareWalk
#print axioms shared
end IHMS2.Routes
