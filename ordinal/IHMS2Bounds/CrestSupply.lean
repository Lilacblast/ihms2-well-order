import IHMS2Bounds.CrestInterval
namespace IHMS2.Terrace
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc Sill Diagonal
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v u z : Col}
variable {P Q : Matrix → Prop} {f : Matrix → Matrix}

theorem bankBasic (g : Bank V n) : Basic n (summit V n) := by
  have eq : Arc.peak V n (ones n) = summit V n := by
    have e : crest n (ones n) = ones (n+1) := by
      funext j
      rcases Nat.lt_or_ge j n with b|b
      · simp [crest,b,ones,show j < n+1 by omega]
      simp [crest,Nat.not_lt_of_ge b]
    rw [Arc.peak,e];rfl
  refine ⟨V,ones n,⟨by rw [eq];exact g.top,g.pos,g.depth,⟨⟨?_,g.fill⟩,?_,?_,?_⟩⟩,eq.symm⟩
  · intro j
    rw [← preRows g.pos [ones (n+1)]];exact g.solid.start j
  · intro j e;simp [ones,e]
  · intro j e;simp [ones,Nat.not_lt_of_ge e]
  intro i b l h _
  simp [ones,g.depth] at h
  have := g.fill _ b l _ g.depth
  omega

def Allows (n : Nat) (T : Matrix) (f : Matrix → Matrix) :=
  (∀ A, earlier A T → Basic n (f A) ∧ MatLT (f A) T) ∧
  ∀ A B, earlier A T → earlier B T → MatLT A B → MatLT (f A) (f B)

def ReadyAt (n : Nat) (T : Matrix) :=
  Basic n T ∧ ∃ f, Allows n T f

theorem stackReady (y : Tree B) (g : Peak (stack (n+1) V B) n v)
    (l : 2 ≤ v 0) : ReadyAt n (Arc.peak (stack (n+1) V B) n v) := by
  let W := stack (n+1) V B
  let f := fun A => summit (joinV W v (A ++ [zero])) n
  have small : ones (n+1) 0 < v 0 := by simp [ones];omega
  refine ⟨⟨_,_,g,rfl⟩,f,?_,?_⟩
  · intro A a
    have len : 1 < (Arc.peak W n v).length := by rw [Arc.peakLen];exact Nat.succ_lt_succ g.pos
    have r := addBelow (basePicked g).tree len a.2
    have q := copyStack y g l (addZero a.1) (by simp) r
    have top : Std (f A) := by
      apply takeStd q
      obtain ⟨c,L,rfl⟩ := List.exists_cons_of_ne_nil y.ne
      have eq : c = zero := funext (starts y.std.domain.1)
      subst c
      have e : Hill.bump (ones (n+1)) zero = ones (n+1) := by funext j;simp [Hill.bump,zero]
      exact ⟨plusWord (ones (n+1)) L ++ [v],by simp [f,W,stack,joinV,summit,plusWord,e]⟩
    have pos : 0 < (joinV W v (A ++ [zero])).length := by simp [joinV];omega
    exact ⟨bankBasic ⟨top,pos,g.depth,g.filled _⟩,vectorTailBelow g small [] (addZero a.1)⟩
  intro A B _ _ h
  exact vectorTailUp W small [] (nextIncreasing h)

def Preserves (n : Nat) (P : Matrix → Prop) (T : Matrix) :=
  ∃ R : Matrix → Prop, R T ∧ (∀ T U, R T → Entry n T U → R U) ∧
    ∀ {T Z}, R T → Combined n Z T → P T

theorem Preserves.step (v : Preserves n P T) (l : Entry n T U) : Preserves n P U := by
  obtain ⟨R,r,d,h⟩ := v
  exact ⟨R,d _ _ r l,d,h⟩

theorem Preserves.here (v : Preserves n P T) (j : Combined n Z T) : P T := by
  obtain ⟨_,r,_,h⟩ := v
  exact h r j

structure Enough (n : Nat) (P : Matrix → Prop) : Prop where
  tree : ∀ {A}, P A → Tree A
  high : ∀ A, Std A → ∃ T, MatLT A T ∧ ReadyAt n T ∧ Preserves n P T

#print axioms bankBasic
#print axioms stackReady
end IHMS2.Terrace
