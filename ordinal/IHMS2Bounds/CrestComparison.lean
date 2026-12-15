import IHMS2Bounds.DiagonalIndex
namespace IHMS2.Terrace
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc Sill Diagonal
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v u z : Col}
variable {P Q : Matrix → Prop} {f : Matrix → Matrix}

theorem crestSplit (g : Mountain M p) (c : ∀ j, n ≤ j → v j = 0)
    (l : ColLT (anchor M p) (crest n v)) :
    ColLT (anchor M p) v ∨ anchor M p = v := by
  obtain ⟨j,e,b⟩ := l
  rcases Nat.lt_trichotomy j n with w|rfl|w
  · refine .inl ⟨j,fun i t => ?_,?_⟩
    · simpa [crest,Nat.lt_trans t w] using e i t
    simpa [crest,w] using b
  · have z : M j p = 0 := by simpa [crest,ones,anchor] using b
    right
    funext i
    rcases Nat.lt_or_ge i j with t|t
    · simpa [crest,t] using e i t
    rw [c _ t];exact clearUp (M:=M) g z t
  simp [crest,ones,show ¬j<n by omega,show ¬j<n+1 by omega] at b

theorem shortPeak (a : Std A) (q : Tree C) (l : MatLT A C)
    (b : MatLT A (Arc.peak V n v)) (c : ∀ j, n ≤ j → v j = 0) :
    MatLT A (joinV V v C) := by
  have ne : plusWord v C ≠ [] := by simpa [plusWord] using q.ne
  rcases splitTip b with g|rfl|⟨z,R,rfl,u⟩
  · exact extendRight g _
  · exact extend _ _ ne
  apply (samePre V).mpr
  have w : V.length < (V ++ z :: R).length := by simp
  have rd : anchor (rows (V ++ z :: R)) V.length = z := by
    funext j;exact postRows V (z::R) j 0
  rcases crestSplit (a.domain.1 _ w) c (rd.symm ▸ u) with p|p
  · rw [rd] at p
    obtain ⟨x,B,rfl⟩ := List.exists_cons_of_ne_nil q.ne
    have eq : Hill.bump v x = v := by
      funext j
      simp [Hill.bump,show x j = 0 from starts q.std.domain.1 j]
    rw [plusWord,List.map_cons,eq]
    exact .first p
  have hi := suffixShift a q.single l w
  rw [rowsDrop,p,List.length_append,Nat.add_sub_cancel_left,rowsCols] at hi
  exact hi

theorem basePicked (x : Peak V n v) : Rooted V n v := by
  have m := x.top.domain.1 V.length (by simp)
  obtain ⟨r,u⟩ := pickExists (m.canon n) (peakActive V n v).1
  obtain rfl := Nat.eq_zero_of_le_zero ((pickIn x.originDad u).1.bound (m.canon n) x.originDad)
  exact ⟨x.top,x.pos,x.depth,x.rim.start.pos,x.rim.high,x.rim.clear,u⟩

theorem crestJoin (V v A n u) (z : ∀ j, n ≤ j → v j = 0) :
    joinV V v (Arc.peak A n u) = Arc.peak (joinV V v A) n (fun j => v j + u j) := by
  have eq : Hill.bump v (crest n u) = crest n (fun j => v j + u j) := by
    funext j
    rcases Nat.lt_or_ge j n with b|b
    · simp [Hill.bump,crest,b,Nat.add_comm]
    simp [Hill.bump,crest,Nat.not_lt_of_ge b,z _ b]
  simp [joinV,Arc.peak,plusWord,eq]

theorem nestedJoin (V v A u X) :
    joinV V v (joinV A u X) = joinV (joinV V v A) (fun j => v j + u j) X := by
  simp only [joinV,plusJoin,plusAdd,List.append_assoc]

theorem joinTail (V v A X) :
    joinV V v (A ++ X) = joinV (joinV V v A) v X := by
  simp only [joinV,plusJoin,List.append_assoc]

#print axioms shortPeak
#print axioms basePicked
end IHMS2.Terrace
