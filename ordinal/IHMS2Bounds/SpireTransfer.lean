import IHMS2Bounds.SpireOutside
namespace IHMS2.Spire
open Columns Copies Spine Certificate Routes Forest Crown
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

theorem Zone.hit (g : Zone M Y d p t) (a : Std A) (lt : MatLT A (graft (cols M 0 d) t A))
    (l : p < A.length) (u : Unchanged Y (rows A) h p) (z : Y h p = rows A h p + 1)
    (cl : ∀ j, h < j → Y j p = 0) :
    ∃ k B, Next M (d+p) k B ∧ ¬MatLT B (graft (cols M 0 d) t A) := by
  obtain ⟨k,B,q,b⟩ := a.domain.2.1 Y p h l g.mountain u z cl
  cases q with
  | pop w => have := w h;omega
  | copy j s r act e f =>
    have t := (g.dads _ _ _).mpr e
    have act' : Active j (fun i => M i (d+p)) := by
      refine ⟨?_,fun x w => (g.high (by omega : 0 < x) _).trans (act.2 x w)⟩
      change 0 < M j (d+p)
      rw [g.cell]
      exact Nat.lt_of_lt_of_le act.1 (Nat.le_add_right _ _)
    obtain ⟨x,v⟩ := pickExists (g.mt.canon j) act'.1
    rcases g.pick e f v with rfl|⟨rfl,rfl⟩
    · refine ⟨k,_,.copy j (d+s) (d+r) act' t v,?_⟩
      rwa [g.outputEq e f,graftSign]
    have y := suffixRise a u.pre l g.mountain e f (g.outsideZero e f v) b lt
    obtain ⟨i,w⟩ := g.outsideHit e v y rfl
    exact ⟨i,_,.copy 1 (d+s) 0 act' t v,matAsym w⟩

theorem Region.hit (g : Region M Y d p t) (a : Std A) (lt : MatLT A (graft (cols M 0 d) t A))
    (l : p < A.length) (u : Unchanged Y (rows A) h p) (z : Y h p = rows A h p + 1)
    (cl : ∀ j, h < j → Y j p = 0) :
    ∃ k B, Next M (d+p) k B ∧ ¬MatLT B (graft (cols M 0 d) t A) :=
  g.zone.hit a lt l u z cl

theorem Band.hit (g : Band M Y d p) (a : Std A) (lt : MatLT A (graft (cols M 0 d) d A))
    (l : p < A.length) (u : Unchanged Y (rows A) h p) (z : Y h p = rows A h p + 1)
    (cl : ∀ j, h < j → Y j p = 0) :
    ∃ k B, Next M (d+p) k B ∧ ¬MatLT B (graft (cols M 0 d) d A) :=
  g.region.hit a lt l u z cl

def lowerBy (M : Rows) (d t : Nat) : Rows := fun j i => M j (d+i) - inc t j
def padBy (M : Rows) (d t : Nat) : Rows :=
  fun j i => if i < d then M j i else lowerBy M d t j (i-d) + inc t j

theorem slotCell (V : Matrix) (t : Nat) (l : i < A.length) (j) :
    rows (graft V t A) j (V.length+i) = rows A j i + inc t j := by
  rw [graft,postRows,liftRead _ _ l]

theorem alongHinge (v : Hinge V t) (a : Std A) (l : p < A.length) (w : 0 < p)
    (q : Mountain M (V.length+p)) (u : Unchanged M (rows (graft V t A)) h (V.length+p))
    (y : M h (V.length+p) = rows (graft V t A) h (V.length+p)+1)
    (off : ∀ j, h < j → M j (V.length+p) = 0) (lt : MatLT A (apex V t)) :
    ∃ k B, Next M (V.length+p) k B ∧ ¬MatLT B (graft V t A) := by
  let Y := lowerBy M V.length t
  have pre : SameUntil Y (rows A) p := by
    intro i b j
    simp only [Y,lowerBy,u.pre (V.length+i) (by omega) j,
      slotCell V t (Nat.lt_trans b l),Nat.add_sub_cancel]
  have up : M h (V.length+p) = rows A h p + inc t h + 1 :=
    y.trans (by rw [slotCell V t l])
  have free : Unchanged Y (rows A) h p := by
    refine ⟨pre,fun j b => ?_⟩
    simp only [Y,lowerBy,u.below j b,slotCell V t l,Nat.add_sub_cancel]
  have z : Y h p = rows A h p + 1 := by unfold Y lowerBy;omega
  have clear (j) (b : h < j) : Y j p = 0 := by simp [Y,lowerBy,off j b]
  have same : SameUntil M (padBy M V.length t) (V.length+p+1) := by
    intro i b j
    rcases Nat.lt_or_ge i V.length with x|x
    · simp [padBy,x]
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le x
    simp only [padBy,if_neg (Nat.not_lt_of_ge x),Nat.add_sub_cancel_left,lowerBy]
    symm
    apply Nat.sub_add_cancel
    rcases Nat.lt_or_eq_of_le (show r ≤ p by omega) with e|rfl
    · rw [u.pre _ (by omega),slotCell V t (Nat.lt_trans e l)];omega
    rcases Nat.lt_trichotomy j h with jh|rfl|jh
    · rw [u.below _ jh,slotCell V t l];omega
    · omega
    simp [inc,show j ≠ 0 by omega]
  have x : SameUntil (padBy M V.length t) (rows V) V.length := by
    intro i b j
    rw [← same _ (by omega),u.pre _ (by omega),graft,preRows b]
  have band : Zone (padBy M V.length t) Y V.length p t := by
    refine ⟨same.legal (Nat.lt_succ_self _) q,v.depth,?_,
      fun i b l u vis => ?_,?_,fun j => (pre _ w j).trans (starts a.domain.1 j)⟩
    · rw [x 0 v.pos,← preRows v.pos [tip t]]
      exact starts v.top.domain.1 _
    · rw [x i l] at u ⊢
      apply v.mid i b l u
      intro a r s
      rw [← x i l,← x a s];exact vis _ r s
    funext j i
    simp [drop,padBy,Y,bump,Nat.not_lt_of_ge (Nat.le_add_right V.length i)]
  have f := band.hit (h:=h) a (by rw [equalLen x,rowsCols];exact v.rise a lt) l free z clear
  rw [equalLen x,rowsCols] at f
  obtain ⟨k,B,m,b⟩ := f
  exact ⟨k,B,m.transfer band.mt same.flip,b⟩

theorem alongSlot (v : Slot V t) (a : Std A) (l : p < A.length) (w : 0 < p)
    (q : Mountain M (V.length+p)) (u : Unchanged M (rows (graft V t A)) h (V.length+p))
    (y : M h (V.length+p) = rows (graft V t A) h (V.length+p)+1)
    (off : ∀ j, h < j → M j (V.length+p) = 0) (lt : MatLT A (apex V t)) :
    ∃ k B, Next M (V.length+p) k B ∧ ¬MatLT B (graft V t A) :=
  alongHinge v.hinge a l w q u y off lt

def unlift (M : Rows) (d : Nat) : Rows := fun j i => M j (d+i) - inc d j
def fill (M : Rows) (d : Nat) : Rows :=
  fun j i => if i < d then M j i else unlift M d j (i-d) + inc d j

theorem graftCell (V : Matrix) (l : i < A.length) (j) :
    rows (graft V V.length A) j (V.length+i) = rows A j i + inc V.length j := by
  rw [graft,postRows,liftRead _ _ l]

theorem along (v : Base V) (a : Std A) (l : p < A.length) (w : 0 < p)
    (q : Mountain M (V.length+p)) (u : Unchanged M (rows (graft V V.length A)) h (V.length+p))
    (y : M h (V.length+p) = rows (graft V V.length A) h (V.length+p)+1)
    (off : ∀ j, h < j → M j (V.length+p) = 0) (lt : MatLT A (peak V)) :
    ∃ k B, Next M (V.length+p) k B ∧ ¬MatLT B (graft V V.length A) :=
  alongSlot v.slot a l w q u y off lt

#print axioms alongSlot
#print axioms Band.hit
#print axioms along
end IHMS2.Spire
