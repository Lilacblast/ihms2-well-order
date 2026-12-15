import IHMS2Bounds.RowEpsilon
namespace IHMS2.Crown
open Columns Copies Spine Certificate Routes Forest
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

theorem wrapMajor (a : Std (wrap n A)) (b : Below n A) :
    ¬MatLT (diag n A.length) A := by
  intro t
  rcases gap t with ⟨l,_⟩|⟨i,j,_,v,d⟩
  · simp at l
  have e := d.2.2
  rw [diag,colsRead _ v,ladder] at e
  split at e
  next l =>
    have w : i+1 < (wrap n A).length := by simp [wrap,v]
    have f := positionBound a.domain.1 w j
    rw [readWrap _ _ v,ones,if_pos l] at f;omega
  next l => rw [atRow b v (Nat.le_of_not_gt l)] at e;omega

theorem Ready.above (g : Ready (rows R) p h n B) (a : Active h (fun j => rows R j p))
    (w : p < A.length) (d : First (rows A) (rows R) p j) : MatLT (wrap n A) B := by
  have q : j ≤ h := Nat.le_of_not_gt (fun v =>
    Nat.not_lt_zero _ (by simpa only [a.2 _ v] using d.2.2))
  have u : First (rows (wrap n A)) (rows B) (p+1) j := by
    refine ⟨?_,?_,?_⟩
    · rintro (_|i) l k
      · exact (g.fit.root k).symm
      rw [readWrap _ _ (by omega),g.fit.pre _ (by omega),d.1 i (by omega)]
    · intro x y
      rw [readWrap _ _ w,g.fit.edge _ (by omega),d.2.1 x y]
    rw [readWrap _ _ w,g.fit.edge _ q];exact Nat.add_lt_add_right d.2.2 _
  have t := firstAt u (a:=(wrap n A).length) (b:=B.length)
    (by simp [wrap,w]) (by rw [g.len];omega)
  rwa [rowsCols,rowsCols] at t

theorem reflect (a : Std (wrap n A)) (b : Below n A) : Std A := by
  let P R := Std R ∧ ¬ MatLT R A
  obtain ⟨R,⟨v,t⟩,least⟩ := minStd (P:=P) (fun _ f => f.1)
    ⟨_,diagStd n A.length,wrapMajor a b⟩
  have low : Below n R := belowOfLe v (diagStd n A.length) (diagValid _ _).bound
    (least _ ⟨diagStd _ _,wrapMajor a b⟩)
  rcases (matTri _ _).resolve_left t with e|l
  · rwa [← e]
  obtain ⟨p,C,len,x⟩ := splitUpper l v 0
  have bad (i T) (q : Next (rows R) p i T) : MatLT T A := by
    apply Classical.byContradiction;intro z
    apply least T ⟨.move v (.expand len q),z⟩
    have m := q.less (v.domain.1 p (by omega))
    rwa [colsOfLength len] at m
  have h := bad _ _ x
  rw [eraseLast x] at h
  obtain ⟨j,w,d⟩ := (beforeLast len l).resolve_left (fun e => e h)
  cases x with
  | pop z =>
    have e := d.2.2
    rw [z] at e;omega
  | copy h s r act e pick =>
    obtain ⟨B,g⟩ := prepare (wrapStd v low) len low act
    have z : Active h (fun j => rows B j (p+1)) :=
      ⟨by change 0 < rows B h (p+1)
          rw [g.fit.cell (Nat.le_refl _) (Nat.le_refl _)]
          omega,g.clear⟩
    obtain ⟨k,S,f,u⟩ := universal a.domain.2.1 _ g.std.domain.1 (stdBounded g.std)
      (g.above act w d)
    have m := g.fit.replay (v.domain.1 p (by omega)) g.mountain act z e pick k
    rw [Option.some.inj (f.unique (.expand g.len m))] at u
    exact False.elim (u (wrapUp (bad k _ (.copy h s r act e pick)) n))

theorem wrapIff (b : Below n A) : Std (wrap n A) ↔ Std A :=
  ⟨fun a => reflect a b,fun a => wrapStd a b⟩

#print axioms Ready.above
#print axioms reflect
#print axioms wrapIff
end IHMS2.Crown
