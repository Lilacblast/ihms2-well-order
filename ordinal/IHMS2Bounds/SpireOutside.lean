import IHMS2Bounds.SpireSelection
import IHMS2Bounds.ForestSuffix
namespace IHMS2.Spire
open Columns Copies Spine Certificate Routes Forest Crown
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

theorem Zone.outsideZero (g : Zone M Y d p t) (e : dad Y 1 p = some s)
    (a : IsPicked Y 1 p r) (v : IsPicked M 1 (d+p) 0) : Y 0 r = 0 := by
  have mp := (g.dads _ _ _).mpr e
  have f := pickIn mp v
  have z (j) : M j 0 = 0 := by
    have q := g.mt.canon j 0 (Nat.zero_le _)
    cases w : dad M j 0 with
    | none => rwa [w] at q
    | some u => have := (dadPath w).2;omega
  have c := f.1.height (g.mt.canon _) mp
  rw [g.high Nat.zero_lt_one,z] at c
  obtain ⟨u,l,b⟩ := g.root (Nat.le_refl _)
  have m : InR Y 1 p s u := by
    refine ⟨⟨by rw [dadWhenZero (b 1),dadWhenZero c.symm],l⟩,?_⟩
    intro j h
    have q := f.2 j h
    rw [b,← z j];rwa [g.high (by omega : 0 < j)] at q
  rcases Nat.lt_trichotomy u r with q|q|q
  · obtain ⟨x,w,_,small⟩ := obstruction e a Nat.zero_lt_one m q
    have y := belowPicked mp v ((g.candidates (Nat.le_of_lt (dadPath e).2) _ _).mpr w)
      ((g.loss _ _ _).mpr small)
    omega
  · rw [← q,b]
  have j := insideRank (pickIn e a).1.2 (priorRows l (Nat.zero_le 1)) q
  rw [b] at j;omega

theorem Region.outsideZero (g : Region M Y d p t) (e : dad Y 1 p = some s)
    (a : IsPicked Y 1 p r) (v : IsPicked M 1 (d+p) 0) : Y 0 r = 0 :=
  g.zone.outsideZero e a v

theorem suffixRise (a : Std A) (eq : SameUntil Y (rows A) p)
    (l : p < A.length) (g : Mountain Y p) (e : dad Y 1 p = some s)
    (f : IsPicked Y 1 p r) (z : Y 0 r = 0)
    (hit : ¬ MatLT (output Y 1 p s r k) A) (u : MatLT A B) :
    MatLT A (graft (cols Y 0 p) (Y 0 p) B) := by
  have m := (pickIn e f).1
  have rp := (m.candidate (g.canon _) e).1
  obtain ⟨tail,w⟩ := splitTarget (Nat.lt_trans rp l)
  have j : SameUntil Y (rows A) r := fun i v => eq i (Nat.lt_trans v rp)
  rw [← equalLen j] at w
  let C : Matrix := (fun j => rows A j r) :: tail
  have root : rows C 0 0 = 0 := (eq r rp 0).symm.trans z
  have ge : ¬MatLT A C := by
    have t := suffixBound (A:=cols Y 0 r) (B:=C) (w ▸ a) (by simp [C]) root
    rwa [← show A = cols Y 0 r ++ C from w] at t
  have c : MatLT C B := by
    rcases (matTri _ _).resolve_left ge with q|q
    · rw [← q];exact u
    exact matTrans q u
  rw [towerOutput g e m,z,Nat.sub_zero,w,samePre] at hit
  have y : MatLT C (graft (cols Y r (p-r)) (Y 0 p) C) :=
    (towerBelow hit).resolve_right (by simp)
  have d := matTrans y ((graftSign _ _ _ _).mpr c)
  have h := colsAdd Y 0 r (p-r)
  rw [Nat.add_sub_of_le (Nat.le_of_lt rp),Nat.zero_add] at h
  rw [show A = cols Y 0 r ++ C from w,graft,h,List.append_assoc,samePre]
  exact d

theorem Zone.outsideHit (g : Zone M Y d p t) (e : dad Y 1 p = some s)
    (f : IsPicked M 1 (d+p) 0) (u : MatLT A (graft (cols Y 0 p) (Y 0 p) B))
    (b : B = graft (cols M 0 d) t A) :
    ∃ i, MatLT B (output M 1 (d+p) (d+s) 0 i) := by
  have mp := (g.dads _ _ _).mpr e
  have m := (pickIn mp f).1
  have z : M 0 0 = 0 := g.fst
  have q : MatLT B (graft (cols M 0 (d+p)) (M 0 (d+p)) B) := by
    have w := (graftSign (cols M 0 d) t _ _).mpr u
    rw [← b,graft,graft,liftJoin,liftPlus,
      ← List.append_assoc,Nat.add_comm t (Y 0 p)] at w
    rw [g.parts,g.low,graft,graft];exact w
  refine ⟨B.length,?_⟩
  rw [towerOutput g.mt mp m,z,Nat.sub_zero,Nat.sub_zero,
      show cols M 0 0 = [] from rfl,List.nil_append]
  apply towerHit q
  rw [colsSize]
  have := Nat.mul_le_mul_left (B.length+1) (show 1 ≤ d+p by have := (dadPath e).2;omega)
  rw [Nat.mul_one] at this;omega

theorem Region.outsideHit (g : Region M Y d p t) (e : dad Y 1 p = some s)
    (f : IsPicked M 1 (d+p) 0) (u : MatLT A (graft (cols Y 0 p) (Y 0 p) B))
    (b : B = graft (cols M 0 d) t A) :
    ∃ i, MatLT B (output M 1 (d+p) (d+s) 0 i) :=
  g.zone.outsideHit e f u b

theorem Band.outsideZero (g : Band M Y d p) (e : dad Y 1 p = some s)
    (a : IsPicked Y 1 p r) (v : IsPicked M 1 (d+p) 0) : Y 0 r = 0 :=
  g.region.outsideZero e a v

theorem Band.outsideHit (g : Band M Y d p) (e : dad Y 1 p = some s)
    (f : IsPicked M 1 (d+p) 0) (u : MatLT A (graft (cols Y 0 p) (Y 0 p) B))
    (b : B = graft (cols M 0 d) d A) :
    ∃ i, MatLT B (output M 1 (d+p) (d+s) 0 i) :=
  g.region.outsideHit e f u b

#print axioms Band.outsideHit
#print axioms Band.outsideZero
#print axioms suffixRise
end IHMS2.Spire
