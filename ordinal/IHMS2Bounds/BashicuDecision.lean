import IHMS2Bounds.BashicuAlgorithm
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}
variable {f : Nat → Nat → Nat}

open Engine

def Meets (T : Matrix) (p h s : Nat) :=
  ¬MatLT (output (tight (rows T) h p) h p s s (budget T.length p s)) T

theorem hits {s : Nat} (l : s < p) (m : p < T.length)
    (x : ¬MatLT (output M h p s s k) T) :
    ¬MatLT (output M h p s s (budget T.length p s)) T := by
  intro y
  apply x
  rcases Nat.lt_or_ge k (budget T.length p s) with a|a
  · exact matTrans (Public.outputIncreasing a l _ _ _) y
  obtain ⟨D,r⟩ := Public.outputExtend a M h p s s
  rw [r]
  exact Public.appendLess y (budgetLength l m M h s).1 _

theorem checkIff (l : p < T.length) (g : Legal T) :
    Check T p ↔ ∀ h s, Site (rows T) h s p → Meets T p h s := by
  constructor
  · intro a h s q
    have d := tightDad (g p l) q.near
    obtain ⟨u,k,e,v⟩ := a _ h (q.legal (g p l)) (unchanged _ _ _) (by simp [tight])
      (tightActive _ _ _).2
    obtain rfl := Option.some.inj (d.symm.trans e)
    exact hits q.near.2.1 l v
  intro a Y h v o inc _
  obtain ⟨s,d⟩ := posDad v (by omega : 0 < Y h p)
  by_cases same : TailEq (rows T) h s p
  · have q := raiseSite o inc v d same
    have e := tightDad (g p l) q.near
    have b := a h s q
    unfold Meets at b
    rw [programMatch ((q.legal (g p l)).canon _) e (ordinaryRoot e).1 (unchanged _ _ _)] at b
    refine ⟨s,budget T.length p s,d,?_⟩
    rw [programMatch (v.canon _) d (ordinaryRoot d).1 o]
    exact b
  have w := passOfRoot (M:=rows T) l g v (by rw [rowsCols];exact o)
    (by rw [rowsCols];exact inc) d (ordinaryRoot d)
    (fun _ q => False.elim (same q.near.1.tail))
  rw [rowsCols] at w
  obtain ⟨k,x⟩ := w
  exact ⟨_,k,d,x⟩

def ordinaryAt (M : Rows) (n w p : Nat) (target : Vec) : Bool :=
  match seek M n p with
  | none => true
  | some (h,s) =>
    let Y := tight M h p
    !vLT (block (n+1) (connectBlocks Y h p s s (budget w p s))) target

theorem ordinaryIff (b : Below n T) (l : p < T.length) (g : Legal T) :
    ordinaryAt (rows T) n T.length p (block (n+1) T) = true ↔ Check T p := by
  rw [checkIff l g,ordinaryAt]
  cases e : seek (rows T) n p with
  | none =>
    refine iff_of_true rfl ?_
    intro h s q
    have t := (seekIff b l).mpr q
    rw [e] at t; contradiction
  | some hs =>
    obtain ⟨h,s⟩ := hs
    have q := (seekIff b l).mp e
    have u := siteBound b l q
    have a := tightFits (belowRows b) l u
    have t := Nat.le_of_lt q.near.2.1
    have d : Below (n+1) T := fun c y j z => b c y j (by omega)
    simp only [Bool.not_eq_true',Bool.eq_false_iff]
    rw [Ne,flatSign (connectFits a (by omega) t s _) d,connectEq t]
    refine ⟨?_,fun f => f h s q⟩
    intro f j y m
    obtain ⟨rfl,rfl⟩ := q.unique m
    exact f

def ordinaryCheck (a : Data) : Bool :=
  let T := Engine.read a
  let n := width a
  let target := block (n+1) T
  validate a && (List.range T.length).all fun p => ordinaryAt (rows T) n T.length p target

theorem accepted (a : Data) (c : Cofinal f) :
    ordinaryCheck a = true ↔ FromTable f (Engine.read a) := by
  simp only [algorithm,intrinsic c,ordinaryCheck,Bool.and_eq_true,List.all_eq_true,
    List.mem_range,validateIff]
  exact ⟨fun ⟨g,b⟩ => ⟨g,⟨_,readBelow a⟩,fun _ l =>
    (ordinaryIff (readBelow a) l g).mp (b _ l)⟩,fun ⟨g,_,b⟩ =>
    ⟨g,fun _ l => (ordinaryIff (readBelow a) l g).mpr (b _ l)⟩⟩

#print axioms checkIff
#print axioms ordinaryIff
#print axioms accepted
end IHMS2.Bashicu
