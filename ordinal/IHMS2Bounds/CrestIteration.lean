import IHMS2Bounds.CrestInterior
namespace IHMS2.Terrace
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc Sill Diagonal
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v u z : Col}
variable {P Q : Matrix → Prop} {f : Matrix → Matrix}

theorem nextSized (x : Sized n X) : Sized n (X ++ [ones 1]) := by
  refine ⟨(treeNext x.1).1,?_⟩
  intro c m j w
  rcases List.mem_append.mp m with u|u
  · exact x.2 c u j w
  obtain rfl := List.mem_singleton.mp u
  simp [ones,show ¬j < 1 by omega]

theorem plantedAbove (dep : 0 < n) (x : Sized n X) (a : Std A) :
    ∃ T, Planted n X T ∧ MatLT A T := by
  have g := railSpec a (Nat.succ_pos n)
  have q : earlier A (rail (n+1) A) := ⟨a,railsAbove _ a⟩
  obtain ⟨T,r,l,_⟩ := localCofinal (plantMap x g) (fun _ v => (v.tree dep).std) g.tree (by
      simp [summit,numberedLength]) q
  exact ⟨T,r,l⟩

theorem enoughPlanted (dep : 0 < n) (x : Sized n X) (std : ∀ {T}, P T → Tree T)
    (c : Closed P) (m : ∀ U, Planted n X U → P U) : Enough n P := by
  refine ⟨std,?_⟩
  intro A a
  have y := nextSized x
  obtain ⟨_,⟨V,v,_,q,rfl⟩,l⟩ := plantedAbove dep y a
  have sz : (X ++ [ones 1]).length = X.length+1 := by simp
  have z := nextActive X
  have st := stackPreserves y sz z dep x.1 (extend _ _ (by simp)) c m V
  exact ⟨_,l,lowReady v y sz z dep q,st⟩

structure Prepared (n : Nat) (B : Matrix) : Prop where
  closed : Closed (strata B)
  plant : ∀ T, Planted n B T → strata B T
  enough : Enough n (strata B)

theorem prepareClosed (y : Sized n B)
    (ih : ∀ X, earlier X B → Sized n X → Prepared n X) : Closed (strata B) := by
  intro T t h
  refine (strataEq _ _).mpr ⟨t,?_⟩
  intro X e x
  have r := ih X e (y.under x e.2)
  apply r.enough.family.strongClosed r.closed t
  intro A a
  obtain ⟨U,q,i,k⟩ := h _ a
  exact ⟨U,((strataEq _ _).mp q).2 _ e x,i,k⟩

theorem preparePlant (dep : 0 < n) (y : Sized n B)
    (ih : ∀ X, earlier X B → Sized n X → Prepared n X) (t : Planted n B T) :
    strata B T := by
  have w := t.tree dep
  refine (strataEq _ _).mpr ⟨w,?_⟩
  intro X e x
  have r := ih X e (y.under x e.2)
  obtain ⟨V,v,b,std,rfl⟩ := t
  obtain ⟨p,D,l,q⟩ := splitUpper e.2 y.1.std 0
  cases q with
  | pop off =>
    have a := Nat.eq_zero_of_not_pos (fun h => Nat.ne_of_gt
      (y.1.single p h (by omega)) (off 0))
    have eq := (firstTree y.1).eq_of_length (by simp;omega)
    exact False.elim (preNoninc (firstTree x) (by rw [eq];exact e.2))
  | copy j s u act d pick =>
    have h : j < n+1 := Nat.lt_of_not_ge (fun h => Nat.ne_of_gt act.1 (atRow y.2 (by omega) h))
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with lo|rfl
    · exact readyStrong r.enough (lowReady v y l act lo std)
        (stackPreserves y l act lo x e.2 r.closed r.plant V)
    apply r.enough.family.strongClosed r.closed w
    intro A a
    obtain ⟨Z,U,i,k,m,o,u,l⟩ := stackCofinal dep v b y l act std x e.2 a
    have z := (ih Z ⟨i.1.std,m⟩ i).plant U o
    exact ⟨U,((strataEq _ _).mp z).2 _ ⟨x.std,k⟩ x,u,l⟩

theorem prepared (dep : 0 < n) (y : Sized n B) : Prepared n B := by
  induction B using orderWF.induction with
  | h B ih =>
    have c : Closed (strata B) := prepareClosed y ih
    have m (T) (v : Planted n B T) := preparePlant dep y ih v
    exact ⟨c,m,enoughPlanted dep y strataTree c m⟩

theorem everywhere (y : Tree B) : Closed (strata B) ∧ Diagonal.Family (strata B) := by
  obtain ⟨n,b⟩ := stdBounded y.std
  have u : Below (n+1+1) B := fun c m j l => b c m j (by omega)
  have r := prepared (Nat.succ_pos n) ⟨y,u⟩
  exact ⟨r.closed,r.enough.family⟩

#print axioms enoughPlanted
#print axioms preparePlant
#print axioms prepared
#print axioms everywhere
end IHMS2.Terrace
