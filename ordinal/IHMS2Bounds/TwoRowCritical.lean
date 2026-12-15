import IHMS2Bounds.TwoRowHierarchy
namespace IHMS2.Ridge
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem diagLower (s : Std A) (b : Below 2 A) (t : EarlierFixed A T) : ¬MatLT T A := by
  induction A using orderWF.induction generalizing T with
  | h A ih =>
    intro l
    have d := t.1.std
    have h := t.2 _ ⟨d,l⟩
    have u := (rowSegment d 2).mpr (matTrans l ((rowSegment s 2).mp b))
    have q := hierarchy d u
    have z := q.up .zero d (by
      obtain ⟨c,L,e⟩ := List.exists_cons_of_ne_nil t.1.ne
      rw [e];exact .shorter)
    rw [h] at z
    exact ih _ ⟨d,l⟩ d u (q.inSet .zero) z

def Simultaneous (T : Matrix) :=
  Tree T ∧ ∀ A, Std A → Below 2 A → levelAt A T = T

theorem allFixed (w : 2 ≤ n) : Simultaneous [zero,ones (n+1)] :=
  ⟨⟨(Public.topSharp n).1,by simp,apexSingle n⟩,fun _ a b => rowClosure a b w⟩

theorem firstCritical (t : Simultaneous T) : ¬MatLT T [zero,ones 3] := by
  intro h
  have d := t.1.std
  have u := (rowSegment d 2).mpr h
  have q := hierarchy d u
  have g := q.up .zero d (by
    obtain ⟨c,L,e⟩ := List.exists_cons_of_ne_nil t.1.ne
    rw [e];exact .shorter)
  rw [t.2 _ d u] at g
  exact diagLower d u (q.inSet .zero) g

theorem twoRowCritical : Simultaneous [zero,ones 3] ∧
    ∀ T, Simultaneous T → ¬MatLT T [zero,ones 3] :=
  ⟨allFixed (Nat.le_refl 2),fun _ t => firstCritical t⟩

#print axioms diagLower
#print axioms twoRowCritical
end IHMS2.Ridge
