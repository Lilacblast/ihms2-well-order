import IHMS2Bounds.PairSeries
namespace IHMS2.Ledge
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem Reset.expand (g : Reset V) (k) :
    output (rows (pair V)) 1 (V.length+1) V.length V.length k = flight V (k+1) := by
  have p := rowsPre V [ones 2,double]
  have z : (fun j => rows (pair V) j V.length) = ones 2 := funext (pairBefore _)
  change cols (rows (pair V)) 0 V.length = V at p
  rw [output,Nat.add_sub_cancel_left,Nat.mul_one,colsEnd,p,z,List.append_assoc,
    flight,stepCols]
  have t : (fun j => stair j 0) = ones 2 := twoTip.symm
  rw [t,List.singleton_append]
  congr 2
  simp only [cols]
  apply List.map_congr_left
  intro i _
  funext j
  simp only [Nat.zero_add,g.stream]

theorem Launch.expand (g : Launch V) (k) :
    output (rows (pair V)) 1 (V.length+1) V.length V.length k = flight V (k+1) :=
  g.reset.expand k

theorem Reset.fs (g : Reset V) (k) :
    Public.FS (some (pair V)) k (some (flight V (k+1))) := by
  rw [← g.expand]
  exact .expand (pairLen _) (.copy _ _ _ (pairActive V) g.dad g.pick)

theorem Launch.fs (g : Launch V) (k) :
    Public.FS (some (pair V)) k (some (flight V (k+1))) :=
  g.reset.fs k

theorem Reset.smaller (g : Reset V) (k) : MatLT (flight V (k+1)) (pair V) := by
  have q := (Next.copy _ _ _ (pairActive V) g.dad g.pick (k:=k)).less
    (g.top.domain.1 (V.length+1) (by simp))
  rwa [g.expand,colsOfLength (pairLen _)] at q

theorem Launch.smaller (g : Launch V) (k) : MatLT (flight V (k+1)) (pair V) :=
  g.reset.smaller k

theorem flightEnd (V k) : flight V (k+1) = apex (flight V k) (k+1) := by
  rw [flight,colsEnd,apex,flight,List.append_assoc]
  rfl

theorem Launch.filled (g : Launch V) (k) : Filled 2 (flight V k) := by
  intro i u l j w
  rcases Nat.lt_or_ge i V.length with t|t
  · rw [flight,preRows t];exact g.fill i u t j w
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le t
  simp only [flight,List.length_append,colsSize] at l
  rw [flight,postRows,colsRead _ (by omega)]
  rcases Nat.eq_zero_or_pos j with rfl|q
  · exact Nat.succ_pos _
  obtain rfl : j = 1 := by omega
  exact Nat.zero_lt_one

theorem Launch.slot (g : Launch V) (k) : Slot (flight V k) (k+1) := by
  have v := g.filled k
  exact ⟨by rw [← flightEnd];exact .move g.top (g.fs _),
    by have := g.pos;simp [flight];omega,Nat.succ_pos _,
    fun i u l => v i u l 0 (by decide),fun i u l _ => v i u l 1 (by decide)⟩

theorem Reset.hinge (g : Reset V) (k) : Hinge (flight V k) (k+1) := by
  have t : Std (apex (flight V k) (k+1)) := by
    rw [← flightEnd];exact .move g.top (g.fs _)
  have core : Single (flight V k) := by
    intro i b l
    rcases Nat.lt_or_ge i V.length with h|h
    · rw [flight,preRows h];exact g.core i b h
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [flight,List.length_append,colsSize] at l
    rw [flight,postRows,colsRead _ (by omega)]
    exact Nat.succ_pos _
  refine ⟨t,by have := g.pos;simp [flight];omega,Nat.succ_pos _,core,?_⟩
  intro i b l u vis
  rcases Nat.lt_or_ge i V.length with h|h
  · have m := core i b l
    have kp : 0 < k := by omega
    have w := vis (V.length+0) h (by simp [flight];omega)
    rw [flight,postRows,colsRead _ kp] at w
    exact False.elim (Nat.not_lt_of_ge m w)
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [flight,List.length_append,colsSize] at l
  rw [flight,postRows,colsRead _ (by omega)]
  exact Nat.zero_lt_one

def CommonFixed (A : Matrix) := Std A ∧ ∀ k, phi k A = A

theorem commonAt (a : Tree A)
    (q : ∀ B, earlier B A → ∀ k, ∃ T, Std T ∧ MatLT B T ∧ MatLT T A ∧ phi k T = T) :
    CommonFixed A := by
  refine ⟨a.std,?_⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have r := phiLists k
    have y : Family k A := by
      cases k with
      | zero => exact a
      | succ j => exact ⟨a.std,ih j (Nat.lt_succ_self _)⟩
    apply ((matTri _ _).resolve_left (r.above a.std)).resolve_right
    refine r.least _ a.std _ ⟨y,?_⟩
    intro B b
    obtain ⟨T,t,l,m,w⟩ := q _ b k
    have u := r.up b.1 t l
    rw [w] at u
    exact matTrans u m

theorem Reset.common (g : Reset V) : CommonFixed (pair V) := by
  apply commonAt g.topTree
  intro A a k
  let i := A.length+k
  have s := g.fs i
  have u : Public.LimitAt (some (pair V)) := ⟨_,pairLen _,1,(pairActive V).1⟩
  refine ⟨_,.move g.top s,s.beyond a.1 a.2 g.top.domain.1 (stdBounded g.top) u
    (Nat.le_add_right _ _),g.smaller i,?_⟩
  rw [flightEnd]
  exact hingeFixed (g.hinge i) (by unfold i;omega)

theorem Launch.common (g : Launch V) : CommonFixed (pair V) :=
  g.reset.common

#print axioms commonAt
#print axioms Reset.common
#print axioms Launch.common
end IHMS2.Ledge
