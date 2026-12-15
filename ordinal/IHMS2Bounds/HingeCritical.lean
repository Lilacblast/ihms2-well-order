import IHMS2Bounds.ApexIntervals
namespace IHMS2.Sill
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

def Quotas (T : Matrix) (f : Matrix → Matrix) :=
  (∀ A, earlier A T → Plain (f A)) ∧
  ∀ A B, earlier A T → earlier B T → MatLT A B → MatLT (f A) (f B)

theorem byQuotas {f : Matrix → Matrix} (g : Quotas T f) (a : earlier A T)
    (j : Linked Z U) (l : MatLT (f A) Z) : varphi A U = U := by
  induction A using orderWF.induction generalizing Z U with
  | h A ih =>
    have suf (W R) (v : Linked W R) (b : ¬MatLT W (f A)) : Arc.Common A R := by
      refine ⟨v.tree,?_⟩
      intro D d
      have q : earlier D T := ⟨d.1,matTrans d.2 a.2⟩
      have u := g.2 D A q a d.2
      apply ih D d q v
      rcases (matTri _ _).resolve_left b with e|e
      · rwa [e]
      exact matTrans u e
    obtain ⟨m,next,up⟩ := descend j (g.1 A a) l
    exact (fullHierarchy a.1).fixed (f:=m) (suf _ _ j (matAsym l))
      (fun B r => ⟨suf _ _ (next _ r).1 (fun h => matIrrefl h),(next _ r).2⟩) up

theorem notchQuotas (g : Hinge V (t+1)) (pos : 0 < t) :
    Quotas (apex V (t+1)) (notch V t) :=
  ⟨fun _ a => ⟨_,_,notchHinge g pos a.1 a.2,rfl⟩,fun _ _ _ _ l => notchUp _ _ l⟩

theorem hingeCritical (g : Hinge V (t+1)) (pos : 0 < t) : Critical (apex V (t+1)) :=
  ⟨g.tree,fun _ a => byQuotas (notchQuotas g pos) a (Plain.self ⟨_,_,g,rfl⟩)
    (notchBelow a.1 _ _)⟩

theorem hingeDiagonal (g : Hinge V (t+1)) (pos : 0 < t) :
    varphi (apex V (t+1)) [] = apex V (t+1) :=
  (criticalIff g.top).mp (hingeCritical g pos)

#print axioms byQuotas
#print axioms hingeCritical
#print axioms hingeDiagonal
end IHMS2.Sill
