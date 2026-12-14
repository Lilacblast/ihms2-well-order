import IHMS2.InsertDad

namespace IHMS2.Copies
open Columns Spine

variable {M N : Rows} {r d h j x y z u i : Nat}

theorem OrderedTail.trans (a : OrderedTail M j x y) (b : OrderedTail M j y z) :
    OrderedTail M j x z := by
  intro k low eq
  have before : ∀ m, j < m → m < k → M m x = M m y ∧ M m y = M m z := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro h l
      have aa := a m h (fun n p q => (ih n q p (by omega)).1)
      have bb := b m h (fun n p q => (ih n q p (by omega)).2)
      have := eq m h l
      omega
  exact Nat.le_trans (b k low (fun _ p q => (before _ p q).2))
    (a k low (fun _ p q => (before _ p q).1))

namespace Insert
variable (a : Insert M N r d h)
include a

theorem highDad (t : h ≤ j) : dad N j (r+d) = dad M j r := by
  have e (x : Nat) : x ∈ past N (j+1) (r+d) ↔ x ∈ past M (j+1) r := by
    rcases Nat.lt_or_ge x r with xr|xr
    · rw [pastMem,pastMem,a.outside (Nat.le_refl _) xr]
      exact and_congr_right (fun _ => by omega)
    have z : x ∉ past M (j+1) r := fun m => Nat.not_lt_of_ge xr (pastMem.mp m).2
    refine iff_of_false (fun m => ?_) z
    obtain ⟨n,b⟩ := pastMem.mp m
    have := ((a.middle (Nat.le_refl r) xr b (j+1)).mp n).1
    omega
  cases u : dad M j r with
  | none =>
    apply nonePast.mpr;apply List.eq_nil_iff_forall_not_mem.mpr
    intro x m
    have v := (e x).mp m
    rw [nonePast.mp u] at v;contradiction
  | some z =>
    exact dadFrom ((e z).mpr (pastMem.mpr (dadPath u))) fun x m => dadLast u ((e x).mp m)

theorem internalCompare (a1 : r < x) (b : r < y) (e : dad M j x = dad M j y)
    (l : j < i) (eq : ∀ k, j < k → k < i → M k x = M k y) :
    N i (y+d) ≤ N i (x+d) ↔ M i y ≤ M i x := by
  have pastEq := pastHigher (sharedPast e) (k:=i) l eq
  have imp (u v : Nat) (ru : r < u) (rv : r < v) (t : past M i u = past M i v)
      (le : M i u ≤ M i v) : r ∈ path M (i+1) u → r ∈ path M (i+1) v := by
    have mem (z) (m : r < z) : r ∈ path M (i+1) z ↔ r ∈ past M (i+1) z := by
      rw [pastMem,and_iff_left m]
    rw [mem _ ru,mem _ rv,pastNext,pastNext,t,List.mem_filter,List.mem_filter]
    simp only [decide_eq_true_eq]
    exact fun a => ⟨a.1,Nat.lt_of_lt_of_le a.2 le⟩
  have f := imp x y a1 b pastEq
  have g := imp y x b a1 pastEq.symm
  rw [a.write i x (Nat.le_of_lt a1),a.write i y (Nat.le_of_lt b)]
  constructor
  · intro new
    apply Nat.le_of_not_gt;intro lt
    split at new
    · split at new <;> omega
    next lack =>
      rw [if_neg (fun t => lack ⟨t.1,f (Nat.le_of_lt lt) t.2⟩)] at new
      omega
  intro lt
  split
  next flag =>
    rw [if_pos (show i < h ∧ r ∈ path M (i+1) x from ⟨flag.1,g lt flag.2⟩)]
    omega
  omega

theorem internalOrder (a1 : r < x) (b : r < y) (e : dad M j x = dad M j y)
    (old : OrderedTail M j x y) : OrderedTail N j (x+d) (y+d) := by
  intro k l eq
  have before (i) : j < i → i < k → M i x = M i y := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro u v
      have s (t) (p : j < t) (q : t < i) := ih t q p (by omega)
      have same := eq i u v
      exact Nat.le_antisymm
        ((a.internalCompare b a1 e.symm u (fun t p q => (s t p q).symm)).mp (Nat.le_of_eq same))
        ((a.internalCompare a1 b e u s).mp (Nat.le_of_eq same.symm))
  exact (a.internalCompare a1 b e l before).mpr (old k l before)

#print axioms internalOrder

theorem projected (b : r < y) (xr : r ≤ x) (pair : ChainPair N j (x+d) (y+d)) :
    (x = r → h ≤ j) ∧ ChainPair M j x y := by
  have f := a.father b j
  have high (e : x = r) : h ≤ j := by
    subst x
    apply Nat.le_of_not_gt;intro l
    have m : r ∈ past N (j+1) (r+d) :=
      pastMem.mpr ⟨priorRows a.link l,Nat.lt_add_of_pos_right a.pos⟩
    have e2 := pair.2.trans f
    cases z : dad M j y with
    | none =>
      rw [z] at e2
      rw [nonePast.mp e2] at m;contradiction
    | some u =>
      rw [z] at e2
      have t := dadLast (x:=jump r d u) e2 m
      have q := (dadPath (s:=jump r d u) e2).2
      unfold jump at t q;split at t <;> rename_i test <;> simp [test] at q <;> omega
  refine ⟨high,(a.inner xr j).mp pair.1,optJumpInj (r:=r) (d:=d) ?_⟩
  rw [← f,← pair.2]
  rcases Nat.lt_or_eq_of_le xr with l|l
  · exact (a.father l j).symm
  subst x
  rw [a.highDad (high rfl)]
  cases e : dad M j r with
  | none => rfl
  | some z => simp [jump,(dadPath e).2]

theorem suffixLaw (b : r < y) (xr : r ≤ x) (pair : ChainPair N j (x+d) (y+d))
    (g : Mountain M y) : OrderedTail N j (x+d) (y+d) := by
  obtain ⟨high,old⟩ := a.projected b xr pair
  have t := g.law j _ y (Nat.le_refl y) old
  rcases Nat.lt_or_eq_of_le xr with l|l
  · exact a.internalOrder l b old.2 t
  intro k u eq
  have hi := high l.symm
  rw [a.top xr (by omega),a.top (Nat.le_of_lt b) (by omega)]
  apply t k u
  intro i v w
  rw [← a.top xr (by omega : h ≤ i),← a.top (Nat.le_of_lt b) (by omega : h ≤ i)]
  exact eq i v w

theorem leftLaw (b : r < y) (xr : x ≤ r) (pair : ChainPair N j x (y+d))
    (same : ∀ i, M i r = N i r) (g : Mountain M y) : OrderedTail N j x (y+d) := by
  have pre : SameUntil M N (r+1) := by
    intro i l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with e|e
    · subst i;exact same
    exact a.pre i e
  have old : x ∈ path M j y := by
    rcases Nat.lt_or_eq_of_le xr with v|v
    · exact (a.outside (Nat.le_of_lt b) v _).mp pair.1
    subst x
    exact ((a.middle (Nat.le_of_lt b) (Nat.le_refl _) (Nat.lt_add_of_pos_right a.pos) _).mp pair.1).2.2
  have d1 := (pre.dadEq (Nat.lt_succ_of_le xr) j).trans (pair.2.trans (a.father b j))
  have d2 : dad M j x = dad M j y := by
    apply optJumpInj (r:=r) (d:=d)
    calc
      _ = dad M j x := by
        cases t : dad M j x with
        | none => rfl
        | some z => simp [jump,Nat.lt_of_lt_of_le (dadPath t).2 xr]
      _ = _ := d1
  have no : r ∉ path M (j+1) y := by
    intro m
    have e := pastMem.mpr ⟨m,b⟩
    rw [← sharedPast d2] at e
    exact Nat.not_lt_of_ge xr (pastMem.mp e).2
  have line (i) (u : j < i) : N i (y+d) = M i y :=
    a.off (Nat.le_of_lt b) (fun t => no (priorRows t (by omega)))
  intro i u eq
  rw [line _ u,← pre x (by omega)]
  apply g.law j x y (Nat.le_refl _) ⟨old,d2⟩ i u
  intro k v w
  rw [pre x (by omega),← line _ v]
  exact eq k v w

#print axioms projected
#print axioms suffixLaw
#print axioms leftLaw

theorem middleLaw (b : r < y) (rx : r < x) (xp : x < r+d)
    (pair : ChainPair N j x (y+d)) (base : Mountain N (r+d)) (g : Mountain M y)
    (can : Canonical N j (y+d)) : OrderedTail N j x (y+d) := by
  obtain ⟨jh,mid,old⟩ := (a.middle (Nat.le_of_lt b) (Nat.le_of_lt rx) xp _).mp pair.1
  have hle : h ≤ j := by
    apply Nat.le_of_not_gt;intro l
    have v := retainedAlong (priorRows a.link l) mid (Nat.le_of_lt rx)
    have m := pastMem.mpr ⟨v,rx⟩
    rw [sharedPast pair.2] at m
    have e := a.father b j
    cases t : dad M j y with
    | none =>
      rw [t] at e
      rw [nonePast.mp e] at m;contradiction
    | some z =>
      rw [t] at e
      have q := dadLast (x:=jump r d z) e m
      have v' := (dadPath (s:=jump r d z) (pair.2.trans e)).2
      unfold jump at q v';split at q <;> rename_i t' <;> simp [t'] at v' <;> omega
  have loc := (a.inner (Nat.le_refl _) _).mpr old
  have dip := noDip can loc (Nat.le_of_lt xp) pair.2
  have value : N j (r+d) = N j (y+d) :=
    Nat.le_antisymm (Nat.le_trans (Nat.le_of_eq (a.top (Nat.le_refl _) hle))
      (Nat.le_trans (a.center jh mid (Nat.le_of_lt rx)) (Nat.le_of_eq (pair.rank can)))) dip.1
  have e := dip.2 value
  exact (base.law j x (r+d) (Nat.le_refl _) ⟨mid,pair.2.trans e.symm⟩).trans
    (a.suffixLaw b (Nat.le_refl _) ⟨loc,e⟩ g)

theorem mountain (same : ∀ i, M i r = N i r)
    (base : Mountain N (r+d)) (g : Mountain M y) : Mountain N (y+d) := by
  have can (j) : Canonical N j (y+d) := by
    intro x l
    rcases (Nat.lt_or_ge (r+d) x).symm with v|v
    · exact base.canon j x v
    rw [show x = x-d+d by omega]
    exact a.liftCanon (by omega) ((g.shorter (by omega : x-d ≤ y)).canon j)
  refine ⟨can,?_⟩
  intro j x z l pair
  rcases (Nat.lt_or_ge (r+d) z).symm with t|t
  · exact base.law _ _ _ t pair
  have b' : r < z-d := by omega
  have part := g.shorter (by omega : z-d ≤ y)
  have eq : z = z-d+d := by omega
  rw [eq] at pair ⊢
  rcases (Nat.lt_or_ge r x).symm with xr|xr
  · exact a.leftLaw b' xr pair same part
  rcases Nat.lt_or_ge x (r+d) with xp|xp
  · exact a.middleLaw b' xr xp pair base part (fun i u => can j i (by omega))
  rw [show x = x-d+d by omega] at pair ⊢
  exact a.suffixLaw b' (by omega) pair part

#print axioms middleLaw
#print axioms mountain
end Insert
end IHMS2.Copies
