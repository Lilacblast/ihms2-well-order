import IHMS2Bounds.SpirePaths
namespace IHMS2.Spire
open Columns Copies Spine Certificate Routes Forest Crown
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

theorem Zone.root (g : Zone M Y d p t) (l : i ≤ p) :
    ∃ u, u ∈ path Y 1 i ∧ ∀ j, Y j u = 0 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases e : dad Y 0 i with
    | none => exact ⟨i,memLast _ _ _,g.clear l (g.dadNone l e).1⟩
    | some r =>
      obtain ⟨m,u⟩ := dadPath e
      obtain ⟨b,w,v⟩ := ih r u (by omega)
      exact ⟨b,transit w m,v⟩

theorem Region.root (g : Region M Y d p t) (l : i ≤ p) :
    ∃ u, u ∈ path Y 1 i ∧ ∀ j, Y j u = 0 :=
  g.zone.root l

theorem Zone.right (g : Zone M Y d p t) (l : i ≤ p) (a : 2 ≤ j) (m : r ∈ path M j (d+i)) :
    d ≤ r := by
  obtain ⟨u,v,w⟩ := g.root l
  apply Nat.le_of_not_gt;intro z
  have q := insideRank (priorRows m a) (g.joinPath.mpr v) (by omega)
  rw [g.high Nat.zero_lt_one,w] at q
  exact Nat.not_lt_zero _ q

theorem Region.right (g : Region M Y d p t) (l : i ≤ p) (a : 2 ≤ j) (m : r ∈ path M j (d+i)) :
    d ≤ r :=
  g.zone.right l a m

theorem Zone.dadHigh (g : Zone M Y d p t) (l : i ≤ p) (a : 0 < j) :
    dad M j (d+i) = (dad Y j i).map (d+·) := by
  cases y : dad Y j i with
  | some r => exact (g.dads _ _ _).mpr y
  | none =>
    cases e : dad M j (d+i) with
    | none => rfl
    | some r =>
      obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (g.right l (by omega) (dadPath e).1)
      rw [(g.dads _ _ _).mp e] at y;contradiction

theorem Region.dadHigh (g : Region M Y d p t) (l : i ≤ p) (a : 0 < j) :
    dad M j (d+i) = (dad Y j i).map (d+·) :=
  g.zone.dadHigh l a

theorem Zone.before (g : Zone M Y d p t) (l : i ≤ p)
    (a : dad Y 0 i = none) (x) : dad M 0 (d+i) ≠ some (d+x) := by
  intro e
  rw [(g.dadNone l a).2] at e
  have := (dadPath e).2;omega

theorem Region.before (g : Region M Y d p t) (l : i ≤ p)
    (a : dad Y 0 i = none) (x) : dad M 0 (d+i) ≠ some (d+x) :=
  g.zone.before l a x

theorem Zone.sameDad (g : Zone M Y d p t) (l : i ≤ p) (v : x ≤ p) :
    dad M j (d+i) = dad M j (d+x) ↔ dad Y j i = dad Y j x := by
  rcases Nat.eq_zero_or_pos j with rfl|a
  · cases y : dad Y 0 i <;> cases z : dad Y 0 x
    · rw [(g.dadNone l y).2,(g.dadNone v z).2];simp
    · rw [(g.dads _ _ _).mpr z]
      simp [g.before l y]
    · rw [(g.dads _ _ _).mpr y]
      simp [Ne.symm (g.before v z _)]
    rw [(g.dads _ _ _).mpr y,(g.dads _ _ _).mpr z];simp
  rw [g.dadHigh l a,g.dadHigh v a]
  cases dad Y j i <;> cases dad Y j x <;> simp

theorem Region.sameDad (g : Region M Y d p t) (l : i ≤ p) (v : x ≤ p) :
    dad M j (d+i) = dad M j (d+x) ↔ dad Y j i = dad Y j x :=
  g.zone.sameDad l v

theorem Zone.mountain (g : Zone M Y d p t) : Mountain Y p := by
  constructor
  · rintro (_|h)
    · exact g.ordinary
    intro i l
    have e := g.mt.canon (h+1) (d+i) (by omega)
    rw [g.high (Nat.succ_pos _),g.dadHigh l (Nat.succ_pos _)] at e
    cases q : dad Y (h+1) i <;> simpa [q,g.high (Nat.succ_pos _)] using e
  intro j x y l m k a b
  have f : ChainPair M j (d+x) (d+y) :=
    ⟨g.joinPath.mpr m.1,(g.sameDad (Nat.le_trans (pathLimit m.1) l) l).mpr m.2⟩
  have z := g.mt.law j _ _ (Nat.add_le_add_left l d) f k a (by
    intro i v w
    rw [g.high (by omega : 0 < i),g.high (by omega : 0 < i),b i v w])
  rwa [g.high (by omega : 0 < k),g.high (by omega : 0 < k)] at z

theorem Region.mountain (g : Region M Y d p t) : Mountain Y p :=
  g.zone.mountain

theorem Zone.candidates (g : Zone M Y d p t) (l : s ≤ p) (h r) :
    InR M h (d+p) (d+s) (d+r) ↔ InR Y h p s r := by
  have f : TailEq M h (d+r) (d+s) ↔ TailEq Y h r s := by
    simp only [TailEq,g.cell,Nat.add_left_inj]
  rw [InR,InR,Tmp,Tmp,f,g.joinPath]
  by_cases w : r ∈ path Y h p
  · rw [g.sameDad (pathLimit w) l]
  simp [w]

theorem Region.candidates (g : Region M Y d p t) (l : s ≤ p) (h r) :
    InR M h (d+p) (d+s) (d+r) ↔ InR Y h p s r :=
  g.zone.candidates l h r

theorem Zone.external (g : Zone M Y d p t) (ph : 0 < h) (a : r < d)
    (e : dad Y h p = some s) (f : InR M h (d+p) (d+s) r) :
    h = 1 ∧ r = 0 := by
  have v : h = 1 := by
    apply Classical.byContradiction;intro n
    exact Nat.not_le_of_gt a (g.right (Nat.le_refl _) (by omega) f.1.2)
  subst h
  refine ⟨rfl,Nat.eq_zero_of_not_pos (fun z => ?_)⟩
  have q := f.1.1
  rw [g.dadHigh (Nat.le_of_lt (dadPath e).2) Nat.zero_lt_one] at q
  cases w : dad Y 1 s with
  | none =>
    rw [w] at q
    have u := g.mt.canon 1 r (by omega)
    have lt := insideRank f.1.2 (s:=d+0) (by simp [path];omega) (by omega)
    rw [g.low,g.base,Nat.zero_add] at lt
    have c := g.mid r z a lt (fun x b w => insideRank f.1.2 (s:=x) (by simp [path];omega) b)
    rw [q] at u
    exact Nat.ne_of_gt c u
  | some t =>
    rw [w] at q
    have u := (dadPath (show dad M 1 r = some (d+t) from q)).2
    omega

theorem Region.external (g : Region M Y d p t) (ph : 0 < h) (a : r < d)
    (e : dad Y h p = some s) (f : InR M h (d+p) (d+s) r) :
    h = 1 ∧ r = 0 :=
  g.zone.external ph a e f

theorem Band.root (g : Band M Y d p) (l : i ≤ p) :
    ∃ u, u ∈ path Y 1 i ∧ ∀ j, Y j u = 0 :=
  g.region.root l

theorem Band.right (g : Band M Y d p) (l : i ≤ p) (a : 2 ≤ j) (m : r ∈ path M j (d+i)) :
    d ≤ r :=
  g.region.right l a m

theorem Band.dadHigh (g : Band M Y d p) (l : i ≤ p) (a : 0 < j) :
    dad M j (d+i) = (dad Y j i).map (d+·) :=
  g.region.dadHigh l a

theorem Band.sameDad (g : Band M Y d p) (l : i ≤ p) (v : x ≤ p) :
    dad M j (d+i) = dad M j (d+x) ↔ dad Y j i = dad Y j x :=
  g.region.sameDad l v

theorem Band.mountain (g : Band M Y d p) : Mountain Y p :=
  g.region.mountain

theorem Band.candidates (g : Band M Y d p) (l : s ≤ p) (h r) :
    InR M h (d+p) (d+s) (d+r) ↔ InR Y h p s r :=
  g.region.candidates l h r

theorem Band.external (g : Band M Y d p) (ph : 0 < h) (a : r < d)
    (e : dad Y h p = some s) (f : InR M h (d+p) (d+s) r) :
    h = 1 ∧ r = 0 :=
  g.region.external ph a e f

#print axioms Band.mountain
#print axioms Band.external
end IHMS2.Spire
