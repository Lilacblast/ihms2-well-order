import IHMS2Bounds.SpireEmbedding
namespace IHMS2.Spire
open Columns Copies Spine Certificate Routes Forest Crown
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

def Eps (A : Matrix) : Prop := Std A ∧ enumerate A = A

theorem Hinge.enumBound (v : Hinge V t) (a : Std A) (lt : MatLT A (apex V t)) :
    ¬MatLT (graft V t A) (enumerate A) := by
  induction A using orderWF.induction with
  | h A ih =>
    apply (enumSpec a).2.1
    refine ⟨v.single a lt,?_⟩
    intro B l
    have b := ih B l l.1 (matTrans l.2 lt)
    have t := (graftSign V t _ _).mpr l.2
    rcases (matTri _ _).resolve_left b with eq|q
    · rw [← eq];exact t
    exact matTrans q t

theorem Slot.enumBound (v : Slot V t) (a : Std A) (lt : MatLT A (apex V t)) :
    ¬MatLT (graft V t A) (enumerate A) :=
  v.hinge.enumBound a lt

theorem Hinge.fixed (v : Hinge V t) : Eps (apex V t) := by
  have f : NextTree (apex V t) (apex V t) := by
    refine ⟨v.tree,?_⟩
    intro A e
    rcases (matTri _ _).resolve_left (v.enumBound e.1 e.2) with x|x
    · rw [← x];exact Slot.below e.1 _ _
    exact matTrans x (Slot.below e.1 _ _)
  exact ⟨v.top,((matTri _ _).resolve_left (enumAbove v.top)).resolve_right
    ((enumSpec v.top).2.1 _ f)⟩

theorem Slot.fixed (v : Slot V t) : Eps (apex V t) :=
  v.hinge.fixed

theorem Base.enumBound (v : Base V) (a : Std A) (lt : MatLT A (peak V)) :
    ¬MatLT (graft V V.length A) (enumerate A) :=
  v.slot.enumBound a lt

theorem Base.fixed (v : Base V) : Eps (peak V) :=
  v.slot.fixed

#print axioms Slot.fixed

def nextPeak (A : Matrix) := peak (Numbered.stamp 0 A)

theorem nextFixed (a : Tree A) : Eps (nextPeak A) := (stampBase a).fixed

theorem nextUp (a : Tree A) (b : Tree B) (lt : MatLT A B) :
    MatLT (nextPeak A) (nextPeak B) := by
  rw [nextPeak,nextPeak,stampPeak,stampPeak,Numbered.sign]
  rcases (matTri _ _).resolve_left ((treeNext a).2.2 B b lt) with eq|d
  · rw [← eq];exact extend B _ (by simp)
  exact extendRight d _

theorem nextRows (pos : 0 < n) (l : Below n A) : Below (n+1) (nextPeak A) := by
  rw [nextPeak,stampPeak]
  apply Numbered.numberedBound
  intro c m j h
  rcases List.mem_append.mp m with u|u
  · exact l c u _ h
  obtain rfl := List.mem_singleton.mp u
  simp [ones,show ¬j<1 by omega]

def witness (A : Matrix) := nextPeak (roof A)

theorem witnessPoint (a : Std A) : Eps (witness A) := nextFixed (numberedAll a)

theorem witnessSign (a : Std A) (b : Std B) :
    MatLT (witness A) (witness B) ↔ MatLT A B := by
  have w (X Y) (x : Std X) (y : Std Y) (v : MatLT X Y) : MatLT (witness X) (witness Y) :=
    nextUp (numberedAll x) (numberedAll y) (roofUp v)
  refine ⟨fun t => ?_,w _ _ a b⟩
  rcases matTri A B with l|rfl|l
  · exact l
  · exact False.elim (matIrrefl t)
  exact False.elim (matAsym t (w _ _ b a l))

theorem epsilonEmbedding :
    ∃ f : Matrix → Matrix, (∀ A, Std A → Eps (f A)) ∧
    ∀ A B, Std A → Std B → (MatLT (f A) (f B) ↔ MatLT A B) :=
  ⟨witness,fun _ => witnessPoint,fun _ _ => witnessSign⟩

#print axioms Base.fixed
#print axioms nextFixed
#print axioms nextUp
#print axioms nextRows
#print axioms epsilonEmbedding
end IHMS2.Spire
