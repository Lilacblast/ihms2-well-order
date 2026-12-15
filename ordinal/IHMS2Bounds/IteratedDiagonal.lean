import IHMS2Bounds.SupplyFromReturns
namespace IHMS2.Diagonal
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc Sill
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}
variable {P Q : Matrix → Prop} {f : Matrix → Matrix}

def strata : Matrix → Matrix → Prop :=
  orderWF.fix (C:=fun _ => Matrix → Prop) (fun B e T =>
    Tree T ∧ ∀ X, ∀ h : earlier X B, Tree X → Strong (e X h) T)

theorem strataEq (B T) : strata B T ↔
    Tree T ∧ ∀ X, earlier X B → Tree X → Strong (strata X) T := by
  conv => lhs;rw [strata,WellFounded.fix_eq]
  rfl

theorem strataTree (a : strata B T) : Tree T := ((strataEq B T).mp a).1

theorem smallerKey (y : Index B) (x : Tree X) (l : MatLT X B) : Index X :=
  ⟨x,(rowSegment x.std 2).mpr (matTrans l ((rowSegment y.1.std 2).mp y.2))⟩

structure Complete (B : Matrix) : Prop where
  closed : Closed (strata B)
  nest : ∀ T, Nest B T → strata B T
  supply : Supply (strata B)

theorem stepClosed (y : Index B) (u : ∀ X, earlier X B → Index X → Complete X) :
    Closed (strata B) := by
  intro T t h
  refine (strataEq _ _).mpr ⟨t,?_⟩
  intro X e x
  have r := u X e (smallerKey y x e.2)
  apply strongClosed r.supply r.closed t
  intro A a
  obtain ⟨U,q,i,k⟩ := h _ a
  exact ⟨U,((strataEq _ _).mp q).2 _ e x,i,k⟩

theorem stepNest (y : Index B) (u : ∀ X, earlier X B → Index X → Complete X)
    (t : Nest B T) : strata B T := by
  refine (strataEq _ _).mpr ⟨t.tree,?_⟩
  intro X e x
  have r := u X e (smallerKey y x e.2)
  have w := t.tree
  obtain ⟨V,v,b,std,rfl⟩ := t
  obtain ⟨p,D,l,q⟩ := splitUpper e.2 y.1.std 0
  cases q with
  | pop off =>
    have a := Nat.eq_zero_of_not_pos (fun h => Nat.ne_of_gt
      (y.1.single p h (by omega)) (off 0))
    have eq := (firstTree y.1).eq_of_length (by simp;omega)
    exact False.elim (preNoninc (firstTree x) (by rw [eq];exact e.2))
  | copy j s n act d pick =>
    have h : j < 2 := Nat.lt_of_not_ge (fun h => Nat.ne_of_gt act.1 (atRow y.2 (by omega) h))
    rcases Nat.eq_zero_or_pos j with rfl|z
    · exact strongAt r.supply r.closed r.nest y l act x e.2 v std
    obtain rfl : j = 1 := by omega
    apply strongClosed r.supply r.closed w
    intro A a
    obtain ⟨Z,U,i,k,n,o,w,l⟩ := upperCofinal v b y l act std x e.2 a
    have z := (u Z ⟨i.1.std,n⟩ i).nest U o
    exact ⟨U,((strataEq _ _).mp z).2 _ ⟨x.std,k⟩ x,w,l⟩

theorem complete (y : Index B) : Complete B := by
  induction B using orderWF.induction with
  | h B ih =>
    have c : Closed (strata B) := stepClosed y ih
    have m (T) (v : Nest B T) := stepNest y ih v
    exact ⟨c,m,supplyAt y strataTree c m⟩

theorem firstStratum : strata [zero] = Tree := by
  funext T
  apply propext
  refine ⟨strataTree,fun t => (strataEq _ _).mpr ⟨t,?_⟩⟩
  intro X e x
  exact False.elim (preNoninc (firstTree x) e.2)

theorem successor (x : Tree X) : strata (X ++ [ones 1]) = Strong (strata X) := by
  funext T
  apply propext
  refine ⟨fun y => ((strataEq _ _).mp y).2 X ⟨x.std,extend _ _ (by simp)⟩ x,?_⟩
  intro t
  have m := (strataEq _ _).mp t.1
  refine (strataEq _ _).mpr ⟨m.1,?_⟩
  intro Y e y
  rcases (matTri X Y).resolve_left (fun l => (treeNext x).2.2 Y y l e.2) with rfl|l
  · exact t
  exact m.2 _ ⟨y.std,l⟩ y

#print axioms complete
#print axioms firstStratum
#print axioms successor
end IHMS2.Diagonal
