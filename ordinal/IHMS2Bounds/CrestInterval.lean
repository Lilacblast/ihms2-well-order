import IHMS2Bounds.CrestJoined
namespace IHMS2.Terrace
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc Sill Diagonal
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v u z : Col}
variable {P Q : Matrix → Prop} {f : Matrix → Matrix}

def Basic (n : Nat) (Z : Matrix) := ∃ A u, Peak A n u ∧ Z = Arc.peak A n u

def Combined (n : Nat) (Z T : Matrix) :=
  ∃ V v A u, (∀ j, n ≤ j → v j = 0) ∧ Peak A n u ∧ Z = Arc.peak A n u ∧
    T = Arc.peak (joinV V v A) n (fun j => v j + u j) ∧
    Rooted (joinV V v A) n (fun j => v j + u j) ∧ ¬MatLT T Z

def Entry (n : Nat) (T U : Matrix) :=
  ∃ W v L, Rooted W n v ∧ T = Arc.peak W n v ∧ Std L ∧ L ≠ [] ∧ U = joinV W v L

theorem Combined.tree (l : Combined n Z T) : Tree T := by
  obtain ⟨_,_,_,_,_,_,_,rfl,g,_⟩ := l
  exact g.tree

theorem Basic.self (l : Basic n T) : Combined n T T := by
  obtain ⟨A,u,q,rfl⟩ := l
  have eq : joinV [] zero A = A := by
    have f : Hill.bump zero = id := by funext x j;simp [Hill.bump,zero]
    simp [joinV,plusWord,f]
  refine ⟨[],zero,A,u,fun _ _ => rfl,q,rfl,?_,?_,fun w => matIrrefl w⟩
  · simp [eq,zero]
  simpa [eq,zero] using basePicked q

theorem rootedTail (x : Peak X n z) (a : Peak A n u) (c : Tree C)
    (l : MatLT (Arc.peak X n z) C) (s : MatLT (Arc.peak X n z) (Arc.peak A n u))
    (lo : ∀ j, n ≤ j → v j = 0)
    (g : Rooted (joinV V v A) n (fun j => v j + u j)) (q : Std (C ++ Arc.peak X n z))
    (t : Std (joinV (joinV V v A) (fun j => v j + u j) (C ++ Arc.peak X n z))) :
    Rooted (joinV (joinV (joinV V v A) (fun j => v j + u j) C) (fun j => v j + u j) X)
      n (fun j => v j + u j + z j) := by
  let W := joinV V v A
  let b := fun j => v j + u j
  let R := joinV (joinV W b C) b X
  have sel := joinSelect a x c l s lo g q t
  have len : R.length = W.length + (C.length + X.length) := by simp [R,joinV,Nat.add_assoc]
  rw [joinTail,crestJoin _ _ _ _ _ g.clear] at t sel
  have f : Filled n (Arc.peak R n (fun j => b j + z j)) := by
    have p := g.passage.filled (C ++ Arc.peak X n z)
    rw [joinTail,crestJoin _ _ _ _ _ g.clear] at p;exact p
  change Rooted R n (fun j => b j + z j)
  refine ⟨t,by rw [len];have := x.pos;omega,g.depth,?_,fun j h => Nat.add_pos_left (g.high _ h) _,
    fun j h => by rw [show b j = 0 from g.clear _ h,x.rim.clear _ h],?_⟩
  · intro i h d j e
    rw [← preRows d [crest n (fun j => b j + z j)]]
    exact f i h (by simp;omega) j e
  rw [len];exact sel

theorem descendVector (j : Combined n Z T) (p : Basic n X) (l : MatLT X Z) :
    ∃ f : Matrix → Matrix, (∀ A, earlier A T → Combined n X (f A) ∧ MatLT (f A) T ∧ Entry n T (f A)) ∧
      ∀ A B, earlier A T → earlier B T → MatLT A B → MatLT (f A) (f B) := by
  obtain ⟨V,v,P,u,lo,a,rfl,rfl,g,m⟩ := j
  obtain ⟨D,z,x,rfl⟩ := p
  let W := joinV V v P
  let b := fun j => v j + u j
  let Y := Arc.peak D n z
  refine ⟨fun A => joinV W b (inside Y A),?_,fun _ _ f k lt =>
    (joinVSign _ _ _ _).mpr (insideUp (basePicked x).tree f.1 k.1 lt)⟩
  intro A w
  have small : MatLT Y (Arc.peak W n b) := by
    rcases (matTri _ _).resolve_left m with eq|h
    · rw [show Arc.peak W n b = Arc.peak P n u from eq];exact l
    exact matTrans l h
  obtain ⟨c,h,q,r⟩ := insideBelow (basePicked x).tree g.tree
    (by rw [Arc.peakLen];have := g.pos;omega) g.fixed small w
  have t := g.passage.standard q r
  have y := g.passage.rise q r
  refine ⟨⟨joinV W b (cover Y (A ++ [zero])),b,D,z,g.clear,x,rfl,?_,
    rootedTail x a c h l lo g q t,?_⟩,g.passage.below q,
    _,_,_,g,rfl,q,by simp [inside,Y,Arc.peak],rfl⟩
  · change joinV W b (cover Y (A ++ [zero]) ++ Arc.peak D n z) = _
    rw [joinTail,crestJoin _ _ _ _ _ g.clear]
  exact matAsym (matTrans (extendRight h Y) y)

#print axioms Basic.self
#print axioms rootedTail
#print axioms descendVector
end IHMS2.Terrace
