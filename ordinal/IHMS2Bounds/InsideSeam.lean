import IHMS2Bounds.SeamTrials
namespace IHMS2.Sill
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem entryBase (pos : 0 < n) (g : Offset M Y d (s+p) n v)
    (a : AtSeam M N d n) (e : dad N n d = some t)
    (z : Y 0 s = 0) (q : dad Y n (s+p) = some s)
    (ok : t ∈ path M n (d+(s+p)) → ¬small M n (d+(s+p)) (d+s) t) :
    IsPicked M n (d+(s+p)) 0 := by
  have dp := g.parent q
  have sp := (dadPath q).2
  have td := (dadPath e).2
  have l : M n (d+s) = 0 := by
    rw [g.pre _ sp,clearUp (g.mountain.shorter (Nat.le_of_lt sp)) z (by omega),
        Nat.zero_add,← g.origin,a.low]
  have copy (i) (m : InR N n d t i) : InR M n (d+(s+p)) (d+s) i := by
    have b := Nat.lt_of_le_of_lt (m.1.bound (a.prev.canon _) e) td
    have w : M n i = 0 :=
      (a.agree.pre _ b _).symm.trans ((m.1.height (a.prev.canon _) e).trans (a.root e))
    refine ⟨⟨by rw [dadWhenZero w,dadWhenZero l],(frontPath g b).mpr ?_⟩,?_⟩
    · rw [← a.agree.line];exact m.1.2
    intro j u
    rw [clearUp (g.mt.shorter (by omega)) w (by omega),
      clearUp (g.mt.shorter (by omega)) l (by omega)]
  obtain ⟨r,f⟩ := pickExists (g.mt.canon n) g.active'.1
  have bound := (pickIn dp f).1.bound (g.mt.canon _) dp
  suffices r = 0 by rwa [← this]
  apply Nat.eq_zero_of_not_pos
  intro rpos
  obtain ⟨x,m,_,u⟩ := obstruction dp f pos (copy _ (pickIn e a.zero)) rpos
  have xr := belowPicked dp f m u
  have xd : x < d := by
    apply Nat.lt_of_not_ge;intro dx
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le dx
    have := toRight z pos ((g.candidates q _).mp m).1.2
    omega
  have old := a.prior e xd ((frontPath g xd).mp m.1.2)
    ((m.1.height (g.mt.canon _) dp).trans l)
  have lastOld := copy _ (ordinaryRoot e)
  apply ok lastOld.1.2
  rcases Nat.lt_or_eq_of_le (old.1.bound (a.prev.canon _) e) with lt|rfl
  · exact outerClosed a e g.mt g.active'.2 dp (by omega) lastOld old lt m u
  exact u

theorem entryZero (g : Offset M Y d (s+p) 1 v)
    (a : AtSeam M N d 1) (e : dad N 1 d = some t)
    (z : Y 0 s = 0) (q : dad Y 1 (s+p) = some s)
    (ok : t ∈ path M 1 (d+(s+p)) → ¬small M 1 (d+(s+p)) (d+s) t) :
    IsPicked M 1 (d+(s+p)) 0 :=
  entryBase Nat.zero_lt_one g a e z q ok

theorem apexOffset (a : Std A) (e : A.length = p+1) (k : Active 1 (fun j => rows A j p))
    (b : 0 < p) (q : Std (graft V t A)) :
    Offset (rows (graft V t A)) (rows A) V.length p 1 (inc t) := by
  have eq (j i) (l : i ≤ p) : rows (graft V t A) j (V.length+i) = rows A j i + inc t j :=
    (postRows _ _ _ _).trans (liftRead _ _ (by omega))
  refine ⟨q.domain.1 _ (by simp [graft,e,Nat.add_assoc]),b,starts a.domain.1,
    fun i l j => eq j i (by omega),fun j _ => eq j p (by omega),k,?_,?_⟩
  · simp [eq _ _ (Nat.le_refl _),inc,k.1]
  intro j l
  simp [eq _ _ (Nat.le_refl _),inc,k.2 j l,show j ≠ 0 by omega]

theorem apexSeam (g : Ground V t) (a : Std A) (ne : 0 < A.length) :
    AtSeam (rows (graft V t A)) (rows (apex V t)) V.length 1 := by
  have row (j) : rows (graft V t A) j V.length = inc t j := by
    have u := postRows V (liftWord t A) j 0
    rw [Nat.add_zero,liftRead _ _ ne,starts a.domain.1,Nat.zero_add] at u
    exact u
  refine ⟨(groundTree g).std.domain.1 _ (by simp),⟨?_,?_⟩,row 1,
    apexTip _ _ _,(apexActive _ _).2,by rw [← atOne];exact g.select⟩
  · intro i l j
    rw [apex,graft,preRows l,preRows l]
  intro j l
  obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ l)
  rw [row,apexTip];rfl

#print axioms entryZero
#print axioms apexOffset
end IHMS2.Sill
