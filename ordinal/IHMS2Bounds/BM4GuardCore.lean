import IHMS2.VectorOrder

/- This wrapper has an arithmetic definition for each fixed arithmetic graph G.
   No functionality or totality assertion about G is used in the minimum proof. -/
namespace IHMS2.Address
open Columns Copies Engine
variable {m i j : Nat} {A : Matrix}

def FiniteSource (A : Matrix) :=
  ∃ v : List Nat, v.length = A.length ∧
    Source (rows A) A.length (fun i => v[i]?.getD 0)

theorem finiteIff : FiniteSource A ↔ Certified A := by
  constructor
  · rintro ⟨v,_,s⟩
    exact ⟨_,s⟩
  rintro ⟨b,d⟩
  let v := List.ofFn (fun i : Fin A.length => b i.val)
  have e (i) (h : i < A.length) : v[i]?.getD 0 = b i := by
    simp [v,List.getElem?_ofFn,h]
  refine ⟨v,List.length_ofFn,⟨?_,?_,?_⟩,d.mountain,?_,d.tests⟩
  · intro x hx
    simpa only [e x hx] using d.sizes.bound x hx
  · intro x hx y xy r
    exact d.sizes.inside x hx y xy (by simpa only [e x hx] using r)
  · intro x hx
    simp only [e x hx]
    exact d.sizes.outside x hx
  intro p hp x a
  have hx := Nat.lt_of_le_of_lt (pathLimit a.chain.1) hp
  simpa only [ConeLT,e x hx,e p hp] using d.ordered p hp x a

abbrev Table := Nat → Data → Prop

def Witness (m : Nat) (G : Table) (i : Nat) (d : Data) :=
  G i d ∧ FiniteSource (Engine.read d) ∧ Below m (Engine.read d)

/-- Require witnesses at both ends and descent for every such pair. -/
def Edge (m : Nat) (G : Table) (i j : Nat) :=
  (∃ d, Witness m G i d) ∧ (∃ e, Witness m G j e) ∧
    ∀ d e, Witness m G i d → Witness m G j e → MatLT (Engine.read d) (Engine.read e)

def Minimum (R : Nat → Nat → Prop) :=
  ∀ P : Nat → Prop, (∃ i, P i) → ∃ i, P i ∧ ∀ j, R j i → ¬ P j

theorem noDescent (m : Nat) (G : Table) (f : Nat → Nat)
    (h : ∀ i, Edge m G (f (i+1)) (f i)) : False := by
  have ex (i) := (h i).2.1
  let a := fun i => Classical.choose (ex i)
  have p (i) : Witness m G (f i) (a i) := Classical.choose_spec (ex i)
  let M := fun i => Engine.read (a i)
  have step (i) : MatLT (M (i+1)) (M i) := (h i).2.2 _ _ (p _) (p _)
  refine fixedHeight (m:=m+1) (by omega) M (fun i => finiteIff.mp (p i).2.1)
    (fun i x hx k hk => (p i).2.2 x hx k (by omega)) ?_
  intro i j ij
  induction ij with
  | refl => exact step i
  | @step t _ ih => exact matTrans (step t) ih

theorem fromNoDescent (R : Nat → Nat → Prop)
    (h : ∀ f : Nat → Nat, (∀ i, R (f (i+1)) (f i)) → False) : Minimum R := by
  rintro P ⟨i,hi⟩
  apply Classical.byContradiction
  intro bad
  have pred (x : Subtype P) : ∃ j, P j ∧ R j x.val := by
    apply Classical.byContradiction
    intro b
    exact bad ⟨x.val,x.property,fun j ji pj => b ⟨j,pj,ji⟩⟩
  let step (x : Subtype P) : Subtype P :=
    ⟨Classical.choose (pred x),(Classical.choose_spec (pred x)).1⟩
  let f : Nat → Subtype P := Nat.rec (motive:=fun _ => Subtype P) ⟨i,hi⟩ (fun _ x => step x)
  apply h (fun k => (f k).val)
  intro k
  have hstep : f (k+1) = step (f k) := by unfold f; rfl
  rw [hstep]
  exact (Classical.choose_spec (pred (f k))).2

theorem edgeMinimum (m : Nat) (G : Table) : Minimum (Edge m G) :=
  fromNoDescent _ (noDescent m G)

#print axioms finiteIff
#print axioms edgeMinimum
end IHMS2.Address
