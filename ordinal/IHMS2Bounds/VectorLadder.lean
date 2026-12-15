import IHMS2Bounds.VectorStandard
namespace IHMS2.Hill
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

def rung (V : Matrix) (n : Nat) (A : Matrix) := joinV V (ones n) (A ++ [zero])

theorem rungUp (V n) (l : MatLT A B) : MatLT (rung V n A) (rung V n B) :=
  (joinVSign _ _ _ _).mpr (nextIncreasing l)

theorem rungEq (V n A) : rung V n A = joinV V (ones n) A ++ [ones n] := by
  rw [rung,joinV,plusJoin,joinV,List.append_assoc]
  have z : bump (ones n) zero = ones n := by funext i;simp [bump,zero]
  simp [plusWord,z]

theorem Bank.more (g : Bank V n) (a : Std A) (t : MatLT A (summit V n)) :
    Head n (joinV V (ones n) A) :=
  ofFilled (g.standard a t) (by simp [joinV,List.length_pos_iff.mp g.pos]) (g.filled _)

theorem Bank.rungTree (g : Bank V n) (a : Std A) (t : MatLT A (summit V n)) :
    Tree (rung V n A) ∧ MatLT (rung V n A) (summit V n) := by
  refine ⟨?_,belowSummit (addZero a) _ _⟩
  rw [rungEq]
  exact (successor (g.more a t)).1.tree g.depth

theorem Bank.descend (g : Bank V (n+1)) (pos : 0 < n) (a : Std A)
    (t : MatLT A (summit V (n+1))) : Bank (joinV V (ones (n+1)) A) n := by
  have m := g.more a t
  exact ⟨(successor m).1.std,List.length_pos_iff.mpr m.ne,pos,
    fun i u l j w => g.filled _ _ u l j (by omega)⟩

def numbered : Nat → Matrix → Matrix
  | 0,A => A ++ [zero]
  | k+1,A => Numbered.stamp 0 (numbered k A)

theorem numberedUp (n) (l : MatLT A B) : MatLT (numbered n A) (numbered n B) := by
  induction n with
  | zero => exact nextIncreasing l
  | succ n ih => exact Numbered.increasing ih _

theorem numberedSpec (a : Std A) (n) :
    Std (numbered n A) ∧ numbered n A ≠ [] ∧ Filled n (numbered n A) := by
  induction n with
  | zero => exact ⟨addZero a,by simp [numbered],fun _ _ _ _ l => False.elim (Nat.not_lt_zero _ l)⟩
  | succ n ih =>
    have t := numberedTree ih.1 ih.2.1
    refine ⟨t.std,t.ne,?_⟩
    rintro i b l (_|j) w
    · exact t.single i b l
    rw [numbered,Numbered.size] at l
    rw [numbered,Numbered.readUp l]
    exact ih.2.2 _ b l _ (by omega)

def rail (n : Nat) (A : Matrix) := summit (numbered (n+1) A) n

theorem railSpec (a : Std A) (l : 0 < n) : Bank (numbered (n+1) A) n := by
  obtain ⟨s,u,f⟩ := numberedSpec a (n+1)
  exact ⟨(successor (ofFilled s u f)).1.std,List.length_pos_iff.mpr u,l,
    fun i b c j w => f i b c j (by omega)⟩

theorem railUp (n) (a : Std A) (b : Std B) (l : MatLT A B) :
    MatLT (rail n A) (rail n B) := by
  obtain ⟨_,u,_⟩ := numberedSpec a (n+1)
  obtain ⟨t,w,f⟩ := numberedSpec b (n+1)
  have z := nextLeast u (ofFilled t w f).high (numberedUp (n+1) l)
  have q : MatLT (numbered (n+1) B) (rail n B) := extend _ _ (by simp)
  rcases (matTri _ _).resolve_left z with eq|eq
  · rwa [eq] at q
  exact matTrans eq q

#print axioms railSpec
#print axioms railUp
#print axioms Bank.descend
end IHMS2.Hill
