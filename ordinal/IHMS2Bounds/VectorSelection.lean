import IHMS2Bounds.VectorTrials
namespace IHMS2.Hill
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem Bridge.pick (g : Bridge M Y d p h n) (e : dad Y h p = some s)
    (a : IsPicked Y h p r) (v : IsPicked M h (d+p) x) :
    x = d+r ∨ h = n ∧ x = 0 := by
  have mp := g.parent e
  by_cases low : h = 0
  · subst h
    left
    rw [zeroPick (g.mt.canon _) mp v,zeroPick (g.mountain.canon _) e a]
  have ph := Nat.pos_of_ne_zero low
  have f := pickIn mp v
  have c := g.candidates e
  have sp := (dadPath e).2
  rcases Nat.lt_or_ge x d with l|l
  · exact .inr (g.outside ph l e f)
  left
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le l
  rcases Nat.lt_trichotomy y r with w|w|w
  · obtain ⟨u,m,l,sb⟩ := obstruction e a ph ((c _).mp f) w
    have k := belowPicked mp v ((c _).mpr m)
      ((g.loss sp (m.1.bound (g.mountain.canon _) e)).mpr sb)
    omega
  · rw [w]
  obtain ⟨u,m,l,sb⟩ := obstruction mp v ph ((c _).mpr (pickIn e a))
    (Nat.add_lt_add_left w d)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ u by omega)
  have mi := (c _).mp m
  have k := belowPicked e a mi ((g.loss sp (mi.1.bound (g.mountain.canon _) e)).mp sb)
  omega

theorem Span.pick (g : Span M Y d p h n) (e : dad Y h p = some s)
    (a : IsPicked Y h p r) (v : IsPicked M h (d+p) x) :
    x = d+r ∨ h = n ∧ x = 0 :=
  g.bridge.pick e a v

theorem Span.whole (g : Span M Y d p h n) : Solid M n (d+p) := by
  refine ⟨g.solid.start,?_⟩
  intro i b l j u
  rcases Nat.lt_or_ge i d with w|w
  · exact g.solid.pos _ b w _ u
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le w
  rw [g.pre _ (by omega)]
  simp [ones,u]

theorem Span.lowTarget (g : Span M Y d p n n) (e : dad Y n p = some s)
    (f : IsPicked M n (d+p) 0) : Y n p = 1 := by
  have same := (pickIn (g.parent e) f).1.1
  rw [dadWhenZero (g.solid.start n)] at same
  have w := g.mt.canon n (d+p) (Nat.le_refl _)
  have u := g.mt.canon n (d+s) (Nat.add_le_add_left (Nat.le_of_lt (dadPath e).2) d)
  rw [← same] at u
  rw [g.parent e,g.edge _ (Nat.le_refl _),ones,if_neg (by omega)] at w
  simp [Option.elim,u] at w
  exact w

#print axioms Span.lowTarget
#print axioms Span.pick
end IHMS2.Hill
