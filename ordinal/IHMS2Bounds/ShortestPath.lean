import IHMS2Bounds.ForcedStep
namespace IHMS2.Routes
open Columns Copies Certificate
variable {M N : Rows} {A B C D E L R S T U V X Y Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
def Shortest (A : Matrix) (k : Nat) (T : Matrix) : Prop :=
  Walk A k T ∧ ∀ m, Walk A m T → k ≤ m

inductive Greedy : Matrix → Nat → Matrix → Prop where
  | done (A : Matrix) : Greedy A 0 A
  | more {A B T : Matrix} {i k : Nat} : Choice A T i B → Greedy B k T → Greedy A (k+1) T

theorem Shortest.peel (w : Shortest A (k+1) T) (g : Valid n A) (q : Choice A T i B) :
    Shortest B k T := by
  obtain ⟨u,v,h,_,r,e⟩ := q.forced g w.1
  have z (j) (a : Walk B j T) : k ≤ j := Nat.le_of_succ_le_succ (w.2 _ (.go q.move a))
  have := z _ r
  have : v = k := by omega
  subst v;exact ⟨r,z⟩

theorem Shortest.start (w : Shortest A (k+1) T) (g : Valid n A) (q : Choice A T i B)
    (f : Move A C) (r : Walk C k T) : B = C := by
  have a := f.valid g
  have h := Reaches.noninc ⟨_,r⟩ a
  obtain ⟨_,j,x⟩ := f
  have p := FS.nested q.step x (q.first j C x h)
  obtain ⟨u,v,l,y,e⟩ := r.through a p q.high
  have z := (w.peel g q).2 v y
  have : u = 0 := by omega
  subst u;cases l;rfl

theorem Greedy.shortest (a : Greedy A k T) (g : Valid n A) : Shortest A k T := by
  induction a with
  | done => exact ⟨.stay _,fun _ _ => Nat.zero_le _⟩
  | more q _ ih =>
    have b := ih (q.move.valid g)
    refine ⟨.go q.move b.1,?_⟩
    intro m w
    obtain ⟨u,v,l,_,r,e⟩ := q.forced g w
    have := b.2 _ r
    omega

theorem optimal (g : Valid n A) : Greedy A k T ↔ Shortest A k T := by
  refine ⟨fun a => a.shortest g,?_⟩
  induction k generalizing A with
  | zero => rintro ⟨w,_⟩;cases w;exact .done _
  | succ k ih =>
    intro s
    have lt : MatLT T A := by
      rcases s.1.lower g with e|e
      · subst T;have := s.2 0 (.stay _);omega
      exact e
    obtain ⟨i,B,q⟩ := pick g lt ⟨_,s.1⟩
    exact .more q (ih (q.move.valid g) (s.peel g q))

theorem shortestExists (g : Valid n A) (a : Reaches A T) :
    ∃ k, Greedy A k T ∧ k+T.length ≤ A.length+costBound T.length n := by
  obtain ⟨k,t,m⟩ := leastWitness a
  obtain ⟨i,w,b⟩ := exactLength g a
  have := m i w
  exact ⟨k,(optimal g).mpr ⟨t,m⟩,by omega⟩

/-- A shortest route is unique at every position, even if indices at a pop are not. -/
theorem Shortest.point (a : Shortest A (i+j) T) (g : Valid n A)
    (b : Walk A i B) (c : Walk B j T) (u : Walk A i C) (v : Walk C j T) : B = C := by
  induction i generalizing A with
  | zero => cases b;cases u;rfl
  | succ i ih =>
    rw [Nat.succ_add] at a
    obtain ⟨k,X,q⟩ : ∃ k X, Choice A T k X := by
      have h := (optimal g).mpr a
      cases h with
      | more q => exact ⟨_,_,q⟩
    cases b with
    | go t r =>
      cases u with
      | go s l =>
        obtain rfl := a.start g q t (r.concat c)
        obtain rfl := a.start g q s (l.concat v)
        exact ih (a.peel g q) (t.valid g) r l

#print axioms Shortest.start
#print axioms optimal
#print axioms shortestExists
#print axioms Shortest.point
end IHMS2.Routes
