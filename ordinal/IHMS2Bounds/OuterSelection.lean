import IHMS2Bounds.SeamRoots
namespace IHMS2.Sill
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem frontPath (g : Offset M Y d p h v) (l : r < d) :
    r ∈ path M h (d+p) ↔ r ∈ path M h d := by
  rw [(g.align h).1 _ (Nat.le_refl _) (.inr (by omega)),List.mem_append,pastMem]
  have z : r ∉ (path Y h p).map (d+·) := by
    intro u;obtain ⟨_,_,rfl⟩ := List.mem_map.mp u;omega
  simp [l,z]

theorem localZero (g : Offset M Y d p h v) (e : dad Y h p = some s)
    (l : r < d) (f : InR M h (d+p) (d+s) r) : Y h s = 0 := by
  have sp := (dadPath e).2
  have t : dad Y h s = none := by
    cases u : dad Y h s with
    | none => rfl
    | some i =>
      have b := (dadPath (f.1.1.trans ((g.dads (by omega) (.inl sp) _).mpr u))).2
      omega
  have w := g.mountain.canon h s (by omega)
  rw [t] at w;exact w

theorem highExcluded (g : Offset M Y d p h v) (a : AtSeam M N d n)
    (l : r < d) (f : InR M h (d+p) (d+s) r) : h ≤ n := by
  apply Nat.le_of_not_gt;intro t
  have w := priorRows f.1.2 (show n+1 ≤ h by omega)
  rw [(g.align _).1 _ (Nat.le_refl _) (by omega),nonePast.mp (dadWhenZero a.low),
    List.nil_append] at w
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp w;omega

theorem lowExcluded (g : Offset M Y d p h v) (a : AtSeam M N d n)
    (e : dad Y h p = some s) (l : r < d) (f : InR M h (d+p) (d+s) r) : n ≤ h := by
  apply Nat.le_of_not_gt;intro low
  have sp := (dadPath e).2
  have zero := localZero g e l f
  have chain : ChainPair N h r d := by
    have t := (frontPath g l).mp f.1.2
    have b : Unchanged N M h d := ⟨a.agree.pre,fun j u => a.agree.below _ (by omega)⟩
    refine ⟨by rwa [b.line],?_⟩
    rw [a.agree.pre.dadEq l,a.agree.lowerDad low,f.1.1,
      (g.align _).1.parent (Nat.le_of_lt sp) (.inl sp),dadWhenZero zero]
    rfl
  have eq (j) (u : h < j) : N j r = M j d := by
    rw [a.agree.pre _ l,f.2 _ u,g.pre _ sp,
      clearUp (g.mountain.shorter (by omega)) zero (by omega),Nat.zero_add,g.origin]
  have w := a.prev.law _ _ _ (Nat.le_refl _) chain n low
    (fun j b t => (eq j b).trans (a.agree.below j t).symm)
  rw [a.one,eq n low,a.low] at w
  contradiction

theorem crossRoot (g : Offset M Y d p n v) (a : AtSeam M N d n)
    (e : dad Y n p = some s) (l : r < d) (pick : IsPicked M n (d+p) r)
    (pos : 0 < n) : r = 0 := by
  have mp := g.parent e
  have f := pickIn mp pick
  have sp := (dadPath e).2
  have z := localZero g e l f
  have w : M n (d+s) = 0 := by rw [g.pre _ sp,z,Nat.zero_add,← g.origin,a.low]
  obtain ⟨t,_,et,_⟩ := a.zero
  have td := (dadPath et).2
  have toOld (x) (b : x < d) (m : InR M n (d+p) (d+s) x) : InR N n d t x := by
    apply a.prior et b ((frontPath g b).mp m.1.2)
    exact (m.1.height (g.mt.canon _) mp).trans w
  have toNew (x) (m : InR N n d t x) : InR M n (d+p) (d+s) x := by
    have xd := Nat.lt_of_le_of_lt (m.1.bound (a.prev.canon _) et) td
    have u : M n x = 0 :=
      (a.agree.pre _ xd _).symm.trans ((m.1.height (a.prev.canon _) et).trans (a.root et))
    refine ⟨⟨by rw [dadWhenZero u,dadWhenZero w],(frontPath g xd).mpr ?_⟩,?_⟩
    · rw [← a.agree.line];exact m.1.2
    intro j y
    rw [clearUp (g.mt.shorter (by omega)) u (by omega),
      clearUp (g.mt.shorter (by omega)) w (by omega)]
  have b := (toOld _ l f).1.bound (a.prev.canon _) et
  apply Nat.eq_zero_of_not_pos;intro rpos
  obtain ⟨i,m,_,bad⟩ := obstruction mp pick pos (toNew 0 (pickIn et a.zero)) rpos
  have ir := belowPicked mp pick m bad
  have tmem := toNew _ (ordinaryRoot et)
  have x := outerClosed a et g.mt g.active'.2 mp (by omega) tmem
    (toOld i (by omega) m) (by omega) m bad
  have := belowPicked mp pick tmem x
  omega

#print axioms crossRoot
#print axioms lowExcluded
end IHMS2.Sill
