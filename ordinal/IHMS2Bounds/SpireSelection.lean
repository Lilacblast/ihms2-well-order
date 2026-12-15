import IHMS2Bounds.SpireMountain
namespace IHMS2.Spire
open Columns Copies Spine Certificate Routes Forest Crown
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

theorem bumpCols (M d i k) : cols (bump d M) i k = liftWord d (cols M i k) := by
  simp only [cols,liftWord,List.map_map]
  rfl

theorem bumpTrial (M d h p r) : trial (bump d M) h p r = liftWord d (trial M h p r) := by
  have e : drop (bump d M) r = bump d (drop M r) := rfl
  have f (b W) : rebase (bump d W) b h (bump d W) = bump d (rebase W b h W) := by
    funext j i
    simp only [rebase,Live,bumpPath,delta,bump,Nat.add_sub_add_right]
    omega
  rw [trial,trial,e,f,bumpCols,bumpCols,liftJoin]

theorem Zone.loss (g : Zone M Y d p t) (h s r) :
    small M h (d+p) (d+s) (d+r) ↔ small Y h p s r := by
  rw [smallPrefix,g.eq,small,bumpTrial,bumpTrial,liftSign,small]

theorem Region.loss (g : Region M Y d p t) (h s r) :
    small M h (d+p) (d+s) (d+r) ↔ small Y h p s r :=
  g.zone.loss h s r

theorem Zone.parts (g : Zone M Y d p t) (i) :
    cols M 0 (d+i) = graft (cols M 0 d) t (cols Y 0 i) := by
  rw [prefixData,g.eq,bumpCols,graft]

theorem Region.parts (g : Region M Y d p t) (i) :
    cols M 0 (d+i) = graft (cols M 0 d) t (cols Y 0 i) :=
  g.zone.parts i

theorem Zone.outputEq (g : Zone M Y d p t) (e : dad Y h p = some s)
    (a : IsPicked Y h p r) (k) :
    output M h (d+p) (d+s) (d+r) k = graft (cols M 0 d) t (output Y h p s r k) := by
  have mp := (g.dads _ _ _).mpr e
  have q := (pickIn e a).1
  have m := ((g.candidates (Nat.le_of_lt (dadPath e).2) h r).mpr (pickIn e a)).1
  have f : blockStream M h (d+p) (d+s) (d+r) = bump t (blockStream Y h p s r) := by
    funext j i
    have u : drop M (d+r) = bump t (drop Y r) := by rw [← dropMore,g.eq];rfl
    rw [blockStream,actualColumn (g.mt.canon _) mp m,u,Nat.add_sub_add_left]
    change _ = blockStream Y h p s r j i + inc t j
    rw [blockStream,actualColumn (g.mountain.canon _) e q]
    simp only [Live,bumpPath,delta,bump,Nat.add_sub_add_right]
    omega
  rw [output,output,g.parts,f,Nat.add_sub_add_left,bumpCols,graft,graft,
    liftJoin,List.append_assoc]

theorem Region.outputEq (g : Region M Y d p t) (e : dad Y h p = some s)
    (a : IsPicked Y h p r) (k) :
    output M h (d+p) (d+s) (d+r) k = graft (cols M 0 d) t (output Y h p s r k) :=
  g.zone.outputEq e a k

theorem Zone.pick (g : Zone M Y d p t) (e : dad Y h p = some s)
    (a : IsPicked Y h p r) (v : IsPicked M h (d+p) x) :
    x = d+r ∨ h = 1 ∧ x = 0 := by
  have mp := (g.dads _ _ _).mpr e
  by_cases low : h = 0
  · subst h
    left
    rw [zeroPick (g.mt.canon _) mp v,zeroPick (g.mountain.canon _) e a]
  have ph := Nat.pos_of_ne_zero low
  have f := pickIn mp v
  have c := g.candidates (Nat.le_of_lt (dadPath e).2) h
  rcases Nat.lt_or_ge x d with l|l
  · exact .inr (g.external ph l e f)
  left
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le l
  rcases Nat.lt_trichotomy y r with w|w|w
  · obtain ⟨u,m,l,sb⟩ := obstruction e a ph ((c _).mp f) w
    have k := belowPicked mp v ((c _).mpr m) ((g.loss _ _ _).mpr sb)
    omega
  · rw [w]
  obtain ⟨u,m,l,sb⟩ := obstruction mp v ph ((c _).mpr (pickIn e a))
    (Nat.add_lt_add_left w d)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ u by omega)
  have k := belowPicked e a ((c _).mp m) ((g.loss _ _ _).mp sb)
  omega

theorem Region.pick (g : Region M Y d p t) (e : dad Y h p = some s)
    (a : IsPicked Y h p r) (v : IsPicked M h (d+p) x) :
    x = d+r ∨ h = 1 ∧ x = 0 :=
  g.zone.pick e a v

theorem Band.loss (g : Band M Y d p) (h s r) :
    small M h (d+p) (d+s) (d+r) ↔ small Y h p s r :=
  g.region.loss h s r

theorem Band.parts (g : Band M Y d p) (i) :
    cols M 0 (d+i) = graft (cols M 0 d) d (cols Y 0 i) :=
  g.region.parts i

theorem Band.outputEq (g : Band M Y d p) (e : dad Y h p = some s)
    (a : IsPicked Y h p r) (k) :
    output M h (d+p) (d+s) (d+r) k = graft (cols M 0 d) d (output Y h p s r k) :=
  g.region.outputEq e a k

theorem Band.pick (g : Band M Y d p) (e : dad Y h p = some s)
    (a : IsPicked Y h p r) (v : IsPicked M h (d+p) x) :
    x = d+r ∨ h = 1 ∧ x = 0 :=
  g.region.pick e a v

#print axioms Band.loss
#print axioms Band.outputEq
#print axioms Band.pick
end IHMS2.Spire
