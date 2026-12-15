import IHMS2Bounds.ForestBoundary
namespace IHMS2.Forest
open Columns Copies Spine Certificate Routes
variable {M N : Rows} {A B C D E L R S T U V X Y Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

theorem belowPicked (e : dad M h p = some s) (a : IsPicked M h p r)
    (u : InR M h p s x) (f : small M h p s x) : x < r := by
  obtain ⟨t,xs,d,w,rfl⟩ := a
  obtain rfl := Option.some.inj (d.symm.trans e)
  have o := physicalOrdered M h p t
  rw [w] at o
  exact (selectedSpec o).2 _ (by rw [← w];exact physicalMem.mpr u) f

theorem obstruction (e : dad M h p = some s) (a : IsPicked M h p r)
    (pos : 0 < h) (u : InR M h p s x) (l : x < r) :
    ∃ y, InR M h p s y ∧ x ≤ y ∧ small M h p s y := by
  obtain ⟨t,xs,d,w,rfl⟩ := a
  obtain rfl := Option.some.inj (d.symm.trans e)
  have o := physicalOrdered M h p t
  rw [w] at o
  rw [Numbered.unbiased pos w] at l
  have q := (initialSpec (Y:=M) (h:=h) (p:=p) o).2.2 x
    (by rw [← w];exact physicalMem.mpr u)
  obtain ⟨y,v,b,f,_⟩ := excludedSource (Nat.lt_of_not_ge (fun z => Nat.not_le_of_gt l (q z)))
  rw [← w,physicalMem] at v
  exact ⟨y,v,b,f⟩

theorem prefixPick (z : M 0 b = 0) (g : Mountain M (b+p))
    (t : Mountain (drop M b) p) (e : dad (drop M b) h p = some s)
    (a : IsPicked (drop M b) h p r) : IsPicked M h (b+p) (b+r) := by
  have d : dad M h (b+p) = some (b+s) := by rw [boundaryDad z,e];rfl
  have pos : 0 < M h (b+p) := by
    rw [g.canon h _ (Nat.le_refl _),d];exact Nat.succ_pos _
  obtain ⟨x,f⟩ := pickExists (g.canon h) pos
  by_cases low : h = 0
  · subst h
    rwa [zeroPick (t.canon _) e a,← zeroPick (g.canon _) d f]
  have ph := Nat.pos_of_ne_zero low
  have q := pickIn d f
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (toRight z ph q.1.2)
  rcases Nat.lt_trichotomy y r with v|v|v
  · obtain ⟨u,m,l,sb⟩ := obstruction e a ph ((boundaryRoot z ph _ _ _).mp q) v
    have k := belowPicked d f ((boundaryRoot z ph _ _ _).mpr m) ((smallPrefix _ _ _ _ _ _).mpr sb)
    omega
  · rwa [← v]
  obtain ⟨u,m,l,sb⟩ := obstruction d f ph ((boundaryRoot z ph _ _ _).mpr (pickIn e a))
    (Nat.add_lt_add_left v b)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (toRight z ph m.1.2)
  have k := belowPicked e a ((boundaryRoot z ph _ _ _).mp m) ((smallPrefix _ _ _ _ _ _).mp sb)
  omega

#print axioms obstruction
#print axioms prefixPick
end IHMS2.Forest
