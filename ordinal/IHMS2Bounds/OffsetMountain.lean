import IHMS2Bounds.OffsetLaw
namespace IHMS2.Arc
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem Offset.mountain (g : Offset M Y d p h v) : Mountain Y p := by
  constructor
  · intro j i a
    by_cases l : i < p ∨ j ≤ h
    · have u := g.mt.canon j (d+i) (by omega)
      rw [g.cell a l] at u
      cases y : dad Y j i with
      | some r =>
        have b := (dadPath y).2
        rw [(g.dads a l r).mpr y] at u
        simp only [Option.elim,g.pre _ (show r < p by omega)] at u
        change Y j i = Y j r + 1;omega
      | none =>
        rw [(g.align _).1.parent a l,y] at u
        have w := g.mt.canon j d (Nat.le_add_right _ p)
        rw [g.origin] at w
        change Y j i + v j = (dad M j d).elim 0 (fun x => M j x + 1) at u
        change Y j i = 0
        omega
    obtain rfl : i = p := by omega
    have q : Y j i = 0 := g.active.2 j (by omega)
    rw [dadWhenZero q];exact q
  intro j x y a m k l t
  by_cases b : y < p ∨ k ≤ h
  · have r := pathLimit m.1
    have z : ChainPair M j (d+x) (d+y) :=
      ⟨(g.joinPath a (by omega)).mpr m.1,(g.sameDad (by omega) (by omega) a (by omega)).mpr m.2⟩
    have e := g.mt.law _ _ _ (by omega) z k l (by
      intro u q f
      rw [g.cell (by omega) (by omega),g.cell (by omega) (by omega),t u q f])
    rw [g.cell (by omega) b,g.cell (by omega) (by omega)] at e
    omega
  obtain rfl : y = p := by omega
  have z : Y k y = 0 := g.active.2 k (by omega)
  rw [z];exact Nat.zero_le _

theorem Offset.candidates (g : Offset M Y d p h v) (e : dad Y h p = some s) (r) :
    InR M h (d+p) (d+s) (d+r) ↔ InR Y h p s r := by
  have l := (dadPath e).2
  rw [InR,InR,Tmp,Tmp,g.joinPath (Nat.le_refl _) (.inr (by omega))]
  by_cases w : r ∈ path Y h p
  · rw [g.sameDad (pathLimit w) (.inr (Nat.le_refl _)) (Nat.le_of_lt l) (.inr (Nat.le_refl _))]
    by_cases b : dad Y h r = dad Y h s
    · have t := (show Tmp Y h p s r from ⟨b,w⟩).candidate (g.mountain.canon _) e
      simp only [TailEq,g.pre _ t.1,g.pre _ l,Nat.add_left_inj]
    simp [b]
  simp [w]


#print axioms Offset.mountain
end IHMS2.Arc
