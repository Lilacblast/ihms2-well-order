import IHMS2Bounds.JoinedApex
namespace IHMS2.Sill
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

def Plain (X : Matrix) := ∃ A t, Hinge A t ∧ X = apex A t

def Linked (Z T : Matrix) :=
  ∃ V b A t, Hinge A t ∧ Z = apex A t ∧ T = apex (graft V b A) (b+t) ∧
    Ground (graft V b A) (b+t) ∧ ¬MatLT T Z

theorem Linked.tree (l : Linked Z T) : Tree T := by
  obtain ⟨_,_,_,_,_,_,rfl,g,_⟩ := l
  exact groundTree g

theorem Plain.self (l : Plain T) : Linked T T := by
  obtain ⟨A,t,q,rfl⟩ := l
  have eq : graft [] 0 A = A := by
    have f : liftRow 0 = id := by funext x j;simp [liftRow,inc]
    simp [graft,liftWord,f]
  refine ⟨[],0,A,t,q,rfl,?_,?_,fun w => matIrrefl w⟩
  · rw [eq,Nat.zero_add]
  rw [eq,Nat.zero_add];exact hingeGround q

noncomputable def inside (X A : Matrix) := cover X (A ++ [zero]) ++ X

theorem insideUp (x : Tree X) (a : Std A) (b : Std B) (l : MatLT A B) :
    MatLT (inside X A) (inside X B) := by
  have y := coverUp x (addZero a) (addZero b) (nextIncreasing l)
  exact attachLess y (coverSpec x (addZero a)).1.ne (coverSpec x (addZero b)).1.single
    (starts x.std.domain.1 0) _

theorem insideBelow (x : Tree X) (q : Tree T) (len : 1 < T.length)
    (e : enumerate T = T) (l : MatLT X T) (a : earlier A T) :
    Tree (cover X (A ++ [zero])) ∧ MatLT X (cover X (A ++ [zero])) ∧
    Std (inside X A) ∧ MatLT (inside X A) T := by
  have y := coverSpec x (addZero a.1)
  have low : MatLT X (cover X (A ++ [zero])) := by
    have v := coverUp x a.1 (addZero a.1) (extend A [zero] (by simp))
    rcases (matTri _ _).resolve_left (coverSpec x a.1).2 with eq|w
    · rwa [eq] at v
    exact matTrans w v
  have upper := trees.up (addTreeSpec x (addZero a.1)).1 q.std
    (addTreeBelow x q l ⟨addZero a.1,addBelow q len a.2⟩)
  rw [e] at upper
  refine ⟨y.1,low,putPair y.1 x y.2,?_⟩
  simpa [inside, cover] using attachLess (C:=X) upper y.1.ne q.single (starts x.std.domain.1 0) []

theorem insideSpec (x : Tree X) (g : Ground V t) (l : MatLT X (apex V t))
    (a : earlier A (apex V t)) :
    Tree (cover X (A ++ [zero])) ∧ MatLT X (cover X (A ++ [zero])) ∧
    Std (inside X A) ∧ MatLT (inside X A) (apex V t) :=
  insideBelow x (groundTree g) (by rw [apexLen];have := g.pos;omega) (groundFixed g) l a

def Child (T U : Matrix) :=
  ∃ W b L, Ground W b ∧ T = apex W b ∧ Std L ∧ L ≠ [] ∧ U = graft W b L

theorem descendWith (j : Linked Z T) (p : Plain X) (l : MatLT X Z) :
    ∃ f : Matrix → Matrix, (∀ A, earlier A T → Linked X (f A) ∧ MatLT (f A) T ∧ Child T (f A)) ∧
      ∀ A B, earlier A T → earlier B T → MatLT A B → MatLT (f A) (f B) := by
  obtain ⟨V,b,P,t,a,rfl,rfl,g,m⟩ := j
  obtain ⟨D,h,x,rfl⟩ := p
  let W := graft V b P
  let Y := apex D h
  refine ⟨fun A => graft W (b+t) (inside Y A),?_,fun _ _ f k lt =>
    (graftSign _ _ _ _).mpr (insideUp x.tree f.1 k.1 lt)⟩
  intro A w
  have small : MatLT Y (apex W (b+t)) := by
    rcases (matTri _ _).resolve_left m with eq|v
    · rw [show apex W (b+t) = apex P t from eq];exact l
    exact matTrans l v
  obtain ⟨c,v,z,r⟩ := insideSpec x.tree g small w
  obtain ⟨q,y,u⟩ := groundGraft g z r
  refine ⟨⟨graft W (b+t) (cover Y (A ++ [zero])),b+t,D,h,x,rfl,?_,?_,?_⟩,u,_,_,_,g,rfl,z,by simp [inside,Y,apex],rfl⟩
  · change graft W (b+t) (cover Y (A ++ [zero]) ++ apex D h) = _
    rw [graftTail,graftApex]
  · have pick := joinPicked a x c v l g z q
    let B := graft (graft W (b+t) (cover Y (A ++ [zero]))) (b+t) D
    have len : B.length = W.length + ((cover Y (A ++ [zero])).length + D.length) := by
      simp [B,graft,Nat.add_assoc]
    change Tree (graft W (b+t) (cover Y (A ++ [zero]) ++ apex D h)) at q
    rw [graftTail,graftApex] at q
    have pos : 0 < B.length := by rw [len];have := x.pos;omega
    apply byOrigin q.std pos (by have := x.depth;omega)
    · intro i ip l
      rw [← preRows l [tip (b+t+h)]]
      exact q.single i ip (by simp;omega)
    rw [len]
    rw [graftTail,graftApex] at pick
    exact pick
  exact matAsym (matTrans (extendRight v Y) y)

theorem descend (j : Linked Z T) (p : Plain X) (l : MatLT X Z) :
    ∃ f : Matrix → Matrix, (∀ A, earlier A T → Linked X (f A) ∧ MatLT (f A) T) ∧
      ∀ A B, earlier A T → earlier B T → MatLT A B → MatLT (f A) (f B) := by
  obtain ⟨f,h,k⟩ := descendWith j p l
  exact ⟨f,fun A a => ⟨(h A a).1,(h A a).2.1⟩,k⟩

#print axioms descendWith
#print axioms insideSpec
#print axioms descend
end IHMS2.Sill
