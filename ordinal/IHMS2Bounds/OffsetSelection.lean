import IHMS2Bounds.OffsetTrials
namespace IHMS2.Arc
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

structure Rim (M : Rows) (d n : Nat) (v : Col) : Prop where
  start : Solid M n d
  high : ∀ j, j < n → 0 < v j
  clear : ∀ j, n ≤ j → v j = 0
  marked : ∀ i, 0 < i → i < d → M 0 i < v 0 → Visible M d i → 0 < M n i

theorem Offset.outside (g : Offset M Y d p h v) (c : Rim M d n v)
    (ph : 0 < h) (a : r < d) (e : dad Y h p = some s) (f : InR M h (d+p) (d+s) r) :
    h = n ∧ r = 0 := by
  have l := (dadPath e).2
  have z : Y h s = 0 := by
    have t : dad Y h s = none := by
      cases u : dad Y h s with
      | none => rfl
      | some i =>
        have b := (dadPath (f.1.1.trans ((g.dads (by omega) (.inl l) _).mpr u))).2
        omega
    have w := g.mountain.canon h s (by omega)
    rw [t] at w;exact w
  have low : M h r = v h := by
    have q := zeroDelta (g.mt.canon _) (g.parent e) f.1
    have b := zeroDelta (g.mt.canon _) (g.parent e) (ordinaryRoot (g.parent e)).1
    rw [g.pre _ l,z] at b;omega
  have hn : h ≤ n := by
    apply Nat.le_of_not_gt;intro t
    have w := priorRows f.1.2 (show n+1 ≤ h by omega)
    have zz := (g.origin n).trans (c.clear _ (Nat.le_refl _))
    rw [(g.align _).1 _ (Nat.le_refl _) (by omega),nonePast.mp (dadWhenZero zz),
      List.nil_append] at w
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp w;omega
  obtain rfl : r = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro u
    have w := priorRows f.1.2 ph
    have t := insideRank w (s:=d) (by simp [path];omega) a
    rw [g.origin] at t
    have b := c.marked r u a t (fun x b k => insideRank w (s:=x) (by simp [path];omega) b)
    rcases Nat.eq_or_lt_of_le hn with rfl|j
    · rw [c.clear _ (Nat.le_refl _)] at low;omega
    rw [f.2 n j,g.pre _ l,clearUp (g.mountain.shorter (by omega)) z hn,
      c.clear _ (Nat.le_refl _)] at b
    omega
  rw [c.start.start] at low
  exact ⟨Nat.le_antisymm hn (Nat.le_of_not_gt (fun u => Nat.ne_of_lt (c.high _ u) low)),rfl⟩

structure Buffer (M : Rows) (d n : Nat) (v : Col) : Prop where
  start : Solid M n d
  high : ∀ j, j < n → 0 < v j
  clear : ∀ j, n ≤ j → v j = 0
  cross : ∀ {Y p h s r}, Offset M Y d p h v → 0 < h → r < d → dad Y h p = some s →
    IsPicked M h (d+p) r → h = n ∧ r = 0

theorem Rim.buffer (c : Rim M d n v) : Buffer M d n v :=
  ⟨c.start,c.high,c.clear,fun g w l e f => g.outside c w l e (pickIn (g.parent e) f)⟩

theorem Offset.pickWith (g : Offset M Y d p h v) (cnd : Buffer M d n v) (e : dad Y h p = some s)
    (a : IsPicked Y h p r) (fwd : IsPicked M h (d+p) x) :
    x = d+r ∨ h = n ∧ x = 0 := by
  have mp := g.parent e
  by_cases low : h = 0
  · subst h
    left
    rw [zeroPick (g.mt.canon _) mp fwd,zeroPick (g.mountain.canon _) e a]
  have ph := Nat.pos_of_ne_zero low
  have f := pickIn mp fwd
  have c := g.candidates e
  have sp := (dadPath e).2
  rcases Nat.lt_or_ge x d with l|l
  · exact .inr (cnd.cross g ph l e fwd)
  left
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le l
  rcases Nat.lt_trichotomy y r with w|w|w
  · obtain ⟨u,m,l,sb⟩ := obstruction e a ph ((c _).mp f) w
    have k := belowPicked mp fwd ((c _).mpr m)
      ((g.loss sp (m.1.bound (g.mountain.canon _) e)).mpr sb)
    omega
  · rw [w]
  obtain ⟨u,m,l,sb⟩ := obstruction mp fwd ph ((c _).mpr (pickIn e a))
    (Nat.add_lt_add_left w d)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ u by omega)
  have mi := (c _).mp m
  have k := belowPicked e a mi ((g.loss sp (mi.1.bound (g.mountain.canon _) e)).mp sb)
  omega

theorem Offset.pick (g : Offset M Y d p h v) (cnd : Rim M d n v) (e : dad Y h p = some s)
    (a : IsPicked Y h p r) (fwd : IsPicked M h (d+p) x) :
    x = d+r ∨ h = n ∧ x = 0 :=
  g.pickWith cnd.buffer e a fwd

#print axioms Offset.pick
end IHMS2.Arc
