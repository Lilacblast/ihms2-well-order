import IHMS2Bounds.PrefixSelection
namespace IHMS2.Forest
open Columns Copies Spine Certificate Routes
variable {M N : Rows} {A B C D E L R S T U V X Y Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

theorem prefixOutput (g : Mountain M (b+p)) (t : Mountain (drop M b) p)
    (z : M 0 b = 0) (e : dad (drop M b) h p = some s) (a : IsPicked (drop M b) h p r)
    (k) : output M h (b+p) (b+s) (b+r) k = cols M 0 b ++ output (drop M b) h p s r k := by
  have d : dad M h (b+p) = some (b+s) := by rw [boundaryDad z,e];rfl
  have u := (pickIn d (prefixPick z g t e a)).1
  have q := (pickIn e a).1
  have f : blockStream M h (b+p) (b+s) (b+r) = blockStream (drop M b) h p s r := by
    funext j i
    rw [blockStream,blockStream,actualColumn (g.canon _) d u,
      actualColumn (t.canon _) e q,Nat.add_sub_add_left,dropMore]
  rw [output,output,prefixData,Nat.add_sub_add_left,f,List.append_assoc]

theorem prefixNext (g : Mountain M (b+p)) (t : Mountain (drop M b) p) (z : M 0 b = 0)
    (v : Next (drop M b) p k R) : Next M (b+p) k (cols M 0 b ++ R) := by
  cases v with
  | pop e =>
    rw [← prefixData]
    exact .pop e
  | copy h s r u d f =>
    rw [← prefixOutput g t z d f]
    exact .copy h (b+s) (b+r) u (by rw [boundaryDad z,d];rfl) (prefixPick z g t d f)

theorem rowsDrop (A B : Matrix) : drop (rows (A ++ B)) A.length = rows B :=
  funext fun j => funext (postRows A B j)

theorem rowsPre (A B : Matrix) : cols (rows (A ++ B)) 0 A.length = A := by
  have u : SameUntil (rows (A++B)) (rows A) A.length := fun _ t j => preRows t B j
  rw [equalLen u,rowsCols]

theorem prefixFS (g : Legal (A ++ B)) (j : Legal B) (n : B ≠ [])
    (v : Public.FS (some B) k (some C)) :
    Public.FS (some (A ++ B)) k (some (A ++ C)) := by
  cases v with
  | zero => contradiction
  | @expand _ p _ _ l q =>
    have e : (A++B).length = A.length+p+1 := by rw [List.length_append,l,Nat.add_assoc]
    refine .expand e ?_
    have t := j p (by omega)
    have z : rows (A++B) 0 A.length = 0 := by
      simpa using (postRows A B 0 0).trans (starts j _)
    rw [← rowsDrop A B] at q t
    have a := prefixNext (g _ (by omega)) t z q
    rwa [rowsPre] at a

theorem validStd (g : Std B) : ∃ n, Valid n B :=
  ⟨_,g.domain.1,(stdBounded g).choose_spec⟩

theorem walkStd (g : Std B) (u : Walk B k C) : Std C := by
  induction u with
  | stay => exact g
  | go m _ ih => obtain ⟨_,_,f⟩ := m;exact ih (.move g f)

theorem liftWalk (g : Std (A ++ B)) (t : Std B) (u : Walk B k C) :
    Walk (A ++ B) k (A ++ C) := by
  induction u with
  | stay => exact .stay _
  | go m _ ih =>
    obtain ⟨n,i,f⟩ := m
    have v := prefixFS g.domain.1 t.domain.1 n f
    exact .go ⟨by simp [n],i,v⟩ (ih (.move g v) (.move t f))

theorem replaceSuffix (g : Std (A ++ B)) (t : Std B) (s : Std C) (l : ¬MatLT B C) :
    Std (A ++ C) :=
  walkStd g (liftWalk g t ((allAbove s (validStd t).choose_spec).mpr l).choose_spec)

#print axioms prefixNext
#print axioms prefixFS
#print axioms liftWalk
#print axioms replaceSuffix
end IHMS2.Forest
