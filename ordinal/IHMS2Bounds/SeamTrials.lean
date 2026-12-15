import IHMS2Bounds.ShortOfTip
namespace IHMS2.Sill
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem trialOne (m : r ∈ path M 1 p) : trial M 1 p r =
    cols M 0 p ++ liftWord (M 0 p - M 0 r) (cols (drop M r) 0 (p-r+1)) := by
  have eq : ∀ i, i < p-r+1 → ∀ j, rebase (drop M r) (p-r) 1 (drop M r) j i =
      drop M r j i + inc (M 0 p - M 0 r) j := by
    intro i l j
    cases j with
    | zero =>
      have g : Live (drop M r) 0 i := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with w|rfl
        · exact liveBetween m w
        exact (inDrop (pathLimit m)).mp m
      simp [rebase,g,inc,delta,drop,Nat.add_sub_of_le (pathLimit m)]
    | succ j => simp [rebase,inc]
  exact congrArg (cols M 0 p ++ ·) (offsetCols eq)

theorem trialSuffix (g : rows A 0 0 = 0) (w : U = graft V b A)
    (len : U.length = p+1) (m : V.length ∈ path (rows U) 1 p) (l : V.length < p) :
    trial (rows U) 1 p V.length =
      cols (rows U) 0 p ++ liftWord (rows U 0 p) A := by
  have sz : V.length + A.length = p+1 := by simpa [w,graft] using len
  have z : rows U 0 V.length = b := by
    have f := postRows V (liftWord b A) 0 0
    rw [Nat.add_zero,liftRead _ _ (by omega),g,Nat.zero_add] at f
    exact w.symm ▸ f
  have e : cols (drop (rows U) V.length) 0 (p - V.length + 1) = liftWord b A := by
    rw [w,graft,rowsDrop,show p-V.length+1 = (liftWord b A).length by rw [liftLen];omega,
      rowsCols]
  have t := insideRank m (memLast (rows U) 0 p) l
  rw [z] at t
  rw [trialOne m,e,liftPlus,z,Nat.sub_add_cancel (Nat.le_of_lt t)]

theorem graftNest (V b A t X) :
    graft V b (graft A t X) = graft (graft V b A) (b+t) X := by
  simp only [graft,liftJoin,liftPlus,List.append_assoc]

theorem graftTail (V b A X) :
    graft V b (A ++ X) = graft (graft V b A) b X := by
  simp only [graft,liftJoin,List.append_assoc]

#print axioms trialSuffix
end IHMS2.Sill
