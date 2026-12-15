import IHMS2Bounds.CrownSelection
namespace IHMS2.Crown
open Columns Copies Spine Certificate Routes Forest
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

structure Ready (M : Rows) (p h n : Nat) (A : Matrix) : Prop where
  std : Std A
  len : A.length = p+1+1
  fit : Fits M (rows A) p h n
  clear : ∀ j, h < j → rows A j (p+1) = 0

theorem Ready.mountain (a : Ready M p h n A) : Mountain (rows A) (p+1) :=
  fullPast (Public.standardIff.mp a.std) a.len

theorem beginAt (v : Std (wrap (n+1) L)) (l : L.length = p+1) (b : Below (n+1) L) :
    Ready (rows L) p n (n+1) (wrap (n+1) L) := by
  have u : (wrap (n+1) L).length = p+1+1 := by simp [wrap,l]
  exact ⟨v,u,⟨Nat.lt_succ_self _,fun _ => rfl,
    fun _ e _ => readWrap _ _ (by omega),fun _ _ => readWrap _ _ (by omega)⟩,
    fun j h => atRow (wrapBound b) (by omega) h⟩

theorem Ready.lower (a : Ready M p (h+1) n A) (z : M (h+1) p = 0) :
    ∃ B, Ready M p h n B := by
  have g := a.mountain
  have f := a.fit
  have o : rows A (h+1) (p+1) = 1 := by
    rw [f.cell (Nat.le_refl _) (Nat.le_refl _),z]
  have act : Active (h+1) (fun j => rows A j (p+1)) := ⟨by dsimp;omega,a.clear⟩
  obtain ⟨r,c⟩ := pickExists (g.canon _) act.1
  obtain ⟨s,u,d,q,w⟩ := c
  have pick : IsPicked (rows A) (h+1) (p+1) r := ⟨_,_,d,q,w⟩
  clear w
  have rp := ((pickIn d pick).1.candidate (g.canon _) d).1
  have eq := zeroDelta (g.canon _) d (pickIn d pick).1
  have r0 : r = 0 := by
    cases r with
    | zero => rfl
    | succ r =>
      rw [o,f.cell (by omega : r ≤ p) (Nat.le_refl _)] at eq
      omega
  subst r
  let x := rootCopy (h+1) (fun j => rows A j (p+1)) (fun j => rows A j 0)
  let P := cols (rows A) 0 (p+1)
  let B := P ++ [x]
  have len : B.length = p+1+1 := by simp [B,P]
  have u : Std (output (rows A) (h+1) (p+1) s 0 1) :=
    .move a.std (.expand a.len (.copy _ _ _ act d pick))
  obtain ⟨tail,t⟩ := outputFirst g d pick (k:=1) (by decide)
  have pre : B <+: output (rows A) (h+1) (p+1) s 0 1 := by
    refine ⟨tail,?_⟩
    rw [t];simp [B,P,x]
  have same : SameUntil (rows B) (rows A) (p+1) := by
    intro i m j
    rw [show B = P ++ [x] from rfl,preRows (by simpa [P] using m)]
    exact colsRead _ m j
  have last (j) : rows B j (p+1) = x j := by
    have b := postRows P [x] j 0
    rw [Nat.add_zero,show P.length = p+1 from colsSize _ _ _] at b;exact b
  refine ⟨B,walkStd u (trim (validStd u).choose_spec pre),len,
    ⟨Nat.lt_trans (Nat.lt_succ_self _) f.pos,
      fun j => (same 0 (Nat.succ_pos _) j).trans (f.root j),
      fun i l j => (same (i+1) (Nat.succ_lt_succ l) j).trans (f.pre _ l _),?_⟩,?_⟩
  · intro j b
    rw [last];simp only [x,rootCopy,if_pos (by omega : j < h+1)]
    exact f.edge _ (by omega)
  intro j b
  rw [last];simp only [x,rootCopy,if_neg (by omega : ¬j < h+1)]
  exact f.root _

theorem prepare (v : Std (wrap n L)) (l : L.length = p+1) (b : Below n L)
    (a : Active h (fun j => rows L j p)) : ∃ A, Ready (rows L) p h n A := by
  have low : h < n := Nat.lt_of_not_ge (fun t => Nat.ne_of_gt a.1 (atRow b (by omega) t))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have go : ∀ d, h+d = m → ∃ A, Ready (rows L) p h (m+1) A := by
    suffices t : ∀ d i, h ≤ i → i+d=m → ∃ A, Ready (rows L) p i (m+1) A from
      fun d e => t d h (Nat.le_refl _) e
    intro d
    induction d with
    | zero =>
      rintro i _ e
      rw [Nat.add_zero] at e;subst i;exact ⟨_,beginAt v l b⟩
    | succ d ih =>
      intro i u e
      obtain ⟨A,q⟩ := ih (i+1) (by omega) (by omega)
      exact q.lower (a.2 _ (by omega))
  exact go (m-h) (by omega)

#print axioms Ready.lower
#print axioms prepare
end IHMS2.Crown
