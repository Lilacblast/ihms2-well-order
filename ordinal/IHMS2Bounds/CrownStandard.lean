import IHMS2Bounds.DiagonalRows
namespace IHMS2.Crown
open Columns Copies Spine Certificate Routes Forest
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

theorem wrapMove (g : Valid n A) (t : Std (wrap n A)) (m : Move A B) :
    Std (wrap n B) := by
  obtain ⟨ne,k,v⟩ := m
  cases v with
  | zero => contradiction
  | @expand _ p _ _ l a =>
    cases a with
    | pop =>
      have e := colsOfLength l
      rw [colsEnd] at e
      have pre : wrap n (cols (rows A) 0 p) <+: wrap n A := by
        conv => rhs;rw [← e]
        simp [wrap,List.map_append]
      exact walkStd t (trim (validStd t).choose_spec pre)
    | copy h s r act d pick =>
      obtain ⟨D,a⟩ := prepare t l g.bound act
      have z : Active h (fun j => rows D j (p+1)) := by
        refine ⟨?_,a.clear⟩
        change 0 < rows D h (p+1)
        rw [a.fit.cell (Nat.le_refl _) (Nat.le_refl _)]
        omega
      exact .move a.std (.expand a.len
        (a.fit.replay (g.mountain _ (by omega)) a.mountain act z d pick k))

theorem wrapWalk (g : Valid n A) (a : Std (wrap n A)) (s : Walk A k B) :
    Std (wrap n B) := by
  induction s with
  | stay => exact a
  | go t _ ih => exact ih (t.valid g) (wrapMove g a t)

theorem wrapStd (a : Std A) (b : Below n A) : Std (wrap n A) := by
  have t := diagStd n (A.length+1)
  rw [rise] at t
  exact wrapWalk (diagValid _ _) t (diagWalk a b).choose_spec

theorem wrapTree (pos : 0 < n) (a : Std A) (b : Below n A) :
    Tree (wrap n A) ∧ Below n (wrap n A) :=
  ⟨⟨wrapStd a b,by simp [wrap],wrapSingle pos _⟩,wrapBound b⟩

theorem rowSegment (a : Std A) (n) : Below n A ↔ MatLT A [zero,ones (n+1)] := by
  refine ⟨fun b => topAbove a.domain.1 b,?_⟩
  intro l
  have g := (Public.topSharp n).1
  obtain ⟨k,B,s,h⟩ := universal a.domain.2.1 _ g.domain.1 (stdBounded g) l
  rw [Option.some.inj (s.unique (diagExpand n k))] at h
  exact (((allAbove a (diagValid _ _)).mpr h).choose_spec.valid (diagValid _ _)).bound

#print axioms wrapMove
#print axioms wrapStd
#print axioms wrapTree
#print axioms rowSegment
end IHMS2.Crown
