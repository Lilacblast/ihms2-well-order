import IHMS2Bounds.CrestComparison
namespace IHMS2.Terrace
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc Sill Diagonal
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v u z : Col}
variable {P Q : Matrix → Prop} {f : Matrix → Matrix}

theorem liveShift (z : ∀ j, M j 0 = v j)
    (q : ∀ i, 0 < i → i < d → ∀ j, j < n → v j < M j i)
    (l : i < d) (j) (b : j ≤ n) : 0 ∈ path M j i := by
  induction j with
  | zero => simp [path]
  | succ j ih =>
    obtain ⟨tail,eq⟩ := startZero (ih (by omega))
    apply liveOfHead eq
    intro x m
    have u := ordered M j i
    rw [eq] at u
    have w := pathLimit (R:=M) (j:=j) (i:=i) (v:=x) (by rw [eq];simp [m])
    rw [z]
    exact q x ((List.pairwise_cons.mp u).1 _ m) (by omega) _ b

theorem shiftedTrial (g : ∀ j, rows A j 0 = 0) (f : Filled n A)
    (z : ∀ j, n ≤ j → v j = 0) (w : U = joinV V v A)
    (len : U.length = p+1) (l : V.length < p) :
    trial (rows U) n p V.length =
      cols (rows U) 0 p ++ plusWord (clip n (fun j => rows U j p)) A := by
  have sz : V.length + A.length = p+1 := by simpa [w,joinV] using len
  let R := drop (rows U) V.length
  have rd (i) (a : i < A.length) (j) : R j i = rows A j i + v j := by
    rw [show R = drop (rows U) V.length from rfl,w]
    exact joinCell V v a _
  have base (j) : R j 0 = v j := by rw [rd _ (by omega),g,Nat.zero_add]
  have high (i) (a : 0 < i) (b : i < A.length) (j) (e : j < n) : v j < R j i := by
    rw [rd i b j]
    exact Nat.lt_add_of_pos_left (f i a b j e)
  have eq (i) (a : i < A.length) (j) :
      rebase R (p-V.length) n R j i = rows A j i + clip n (fun j => rows U j p) j := by
    rw [rebase,rd i a j,clip]
    rcases Nat.lt_or_ge j n with x|x
    · have on : Live R j i := liveShift base high a (j+1) x
      rw [if_pos ⟨x,on⟩,if_pos x,delta,base]
      have t : R j (p-V.length) = rows U j p := by simp [R,drop,Nat.add_sub_of_le (by omega : V.length ≤ p)]
      have y := high (p-V.length) (by omega) (by omega) j x
      rw [t] at y ⊢
      omega
    simp [Nat.not_lt_of_ge x,z _ x]
  have hit := offsetCols eq
  rw [rowsCols] at hit
  rw [trial,show p-V.length+1 = A.length by omega,hit]

theorem joinOffset (a : Std A) (e : A.length = p+1) (k : Active n (fun j => rows A j p))
    (b : 0 < p) (z : ∀ j, n ≤ j → v j = 0) (q : Std (joinV V v A)) :
    Offset (rows (joinV V v A)) (rows A) V.length p n v := by
  refine ⟨q.domain.1 _ (by simp [joinV,e,Nat.add_assoc]),b,starts a.domain.1,
    fun i l j => joinCell _ _ (by omega) _,fun j _ => joinCell _ _ (by omega) _,k,?_,?_⟩
  · simp [joinCell V v (show p < A.length by omega),z n (Nat.le_refl _),k.1]
  intro j l
  simp [joinCell V v (show p < A.length by omega),k.2 j l,z _ (by omega : n ≤ j)]

theorem joinSeam (g : Rooted V n v) (a : Std A) (ne : 0 < A.length) :
    AtSeam (rows (joinV V v A)) (rows (Arc.peak V n v)) V.length n := by
  have row (j) : rows (joinV V v A) j V.length = v j := by
    simpa [starts a.domain.1] using joinCell V v ne j
  refine ⟨g.top.domain.1 _ (by simp),⟨?_,?_⟩,by rw [row,g.clear _ (Nat.le_refl _)],
    by simp [atPeak,crest,ones],(peakActive _ _ _).2,g.select⟩
  · intro i l j
    rw [Arc.peak,joinV,preRows l,preRows l]
  intro j l
  rw [row,atPeak,crest,if_pos l]

#print axioms shiftedTrial
#print axioms joinOffset
#print axioms joinSeam
end IHMS2.Terrace
