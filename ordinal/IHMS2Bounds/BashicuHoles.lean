import IHMS2Bounds.BashicuRaising
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}
variable {f : Nat → Nat → Nat}

open Crown Routes

def Hole (A : Matrix) := ∃ T, Roof T A ∧ Single T

theorem Hole.upper (q : Hole A) : Term short A := q.choose_spec.1.top

theorem Hole.tree (q : Hole A) : Tree A := q.choose_spec.1.single q.choose_spec.2

theorem beyondDiag (w : 2 ≤ n) (k : Nat) :
    ∃ T, Std T ∧ Below n T ∧ ¬ Term short T ∧ MatLT (diag n k) T := by
  induction k with
  | zero =>
    have b : Below 2 gapWord := Engine.readBelow exampleWord
    exact ⟨gapWord,gapStd,fun x m j u => b x m j (by omega),notGenerated _,.shorter⟩
  | succ k ih =>
    obtain ⟨T,t,b,m,l⟩ := ih
    rw [rise]
    exact ⟨_,wrapStd t b,wrapBound b,fun x => m (wrapReflect b x),wrapUp l n⟩

theorem abundant (w : 2 ≤ n) (a : Std A) (b : Below n A) :
    ∃ B, Hole B ∧ MatLT A B ∧ Below n B := by
  obtain ⟨U,u,h,m,g⟩ := beyondDiag w A.length
  have x := wrapStd u h
  obtain ⟨B,r⟩ := (outsideIff x).mp (fun q => m (wrapReflect h q))
  have lt := matTrans (wrapUp g n) r.lt
  have dlt : MatLT (diag n A.length) B := by
    apply matTrans _ lt
    rw [← rise,diag,diag,colsEnd]
    exact extend _ _ (by simp)
  refine ⟨B,⟨_,r,wrapSingle (by omega) U⟩,?_,r.bounded (wrapBound h)⟩
  rcases (matTri _ _).resolve_left (diagMajor (n:=n) (A:=A) ⟨a.domain.1,b⟩) with e|e
  · rwa [← e]
  exact matTrans e dlt

structure After (T A : Matrix) : Prop where
  next : Hole A
  lt : MatLT T A
  least : ∀ B, Hole B → MatLT T B → ¬MatLT B A

theorem hasAfter (a : Std T) : ∃ A, After T A := by
  obtain ⟨n,b⟩ := stdBounded a
  obtain ⟨B,v,l,_⟩ := abundant (n:=n+2) (by omega) a
    (fun x m j u => b x m j (by omega))
  obtain ⟨A,⟨x,y⟩,z⟩ := least (P:=fun C => Hole C ∧ MatLT T C)
    (f:=short) (fun _ t => t.1.upper) ⟨B,v,l⟩
  exact ⟨A,x,y,fun _ i j => z _ ⟨i,j⟩⟩

theorem After.bounded (v : After T A) (a : Std T) (w : 2 ≤ n) (b : Below n T) : Below n A := by
  obtain ⟨B,q,l,t⟩ := abundant w a b
  exact belowOfLe v.next.tree.std q.tree.std t (v.least B q l)

#print axioms beyondDiag
#print axioms abundant
#print axioms hasAfter
#print axioms After.bounded
end IHMS2.Bashicu
