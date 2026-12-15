import IHMS2Bounds.BashicuThreshold
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}
variable {f : Nat → Nat → Nat}

def stream (M : Rows) (p s : Nat) (a : Nat → Nat) : Rows := fun j i =>
  let x := s+i%(p-s)
  M j x + if j < a x then (i/(p-s)+1)*(M j p - M j s) else 0

theorem agrees {a : Nat → Nat} (g : Mountain M p) (e : Engine.parent M h p = some s)
    (q : Threshold M s h p a) : stream M p s a = blockStream M h p s s := by
  rw [Engine.parentEq] at e
  have sp := (dadPath e).2
  funext j i
  have b := Nat.mod_lt i (Nat.sub_pos_of_lt sp)
  have eq : s ∈ path M (j+1) (s+i%(p-s)) ↔ Live (drop M s) j (i%(p-s)) := by
    simpa using (inDrop (Y:=M) (j:=j) (Nat.le_add_right s (i%(p-s))))
  rw [blockStream,actualColumn (g.canon _) e (ordinaryRoot e).1]
  simp only [stream,q.iff (Nat.le_add_right s (i%(p-s))) (by omega),eq,delta,drop,
    Nat.add_sub_of_le (Nat.le_of_lt sp),Nat.add_zero]

theorem coordinates (M : Rows) (a : Nat → Nat) (b : i < p-s) (w j) :
    stream M p s a j (w*(p-s)+i) =
    M j (s+i) + if j < a (s+i) then (w+1)*(M j p-M j s) else 0 := by
  have v : 0 < p-s := by omega
  simp [stream,Nat.mul_comm w (p-s),Nat.mul_add_mod,Nat.mul_add_div v,
    Nat.mod_eq_of_lt b,Nat.div_eq_of_lt b]

inductive FromTable (f : Nat → Nat → Nat) : Matrix → Prop where
  | zero : FromTable f []
  | top (n : Nat) : FromTable f [zero,ones (n+1)]
  | pop {A : Matrix} {p : Nat} (a : FromTable f A) (v : A.length = p+1) (z : ∀ j, rows A j p = 0) :
      FromTable f (cols (rows A) 0 p)
  | step {A : Matrix} {p h s : Nat} {table : Nat → Nat} (a : FromTable f A) (v : A.length = p+1)
      (t : Active h (fun j => rows A j p)) (e : Engine.parent (rows A) h p = some s)
      (q : Threshold (rows A) s h p table) (k : Nat) :
      FromTable f (cols (rows A) 0 p ++ cols (stream (rows A) p s table) 0 (f k (p-s)))

theorem algorithm : FromTable f A ↔ Term f A := by
  constructor
  · intro x
    induction x with
    | zero => exact .zero
    | top n => exact .top n
    | pop _ l z ih => exact .pop ih l z
    | @step A p h s t _ l ac e q k ih =>
      rw [agrees (ih.sound.1.domain.1 p (by omega)) e q]
      rw [Engine.parentEq] at e
      exact .next ih l ac e k
  intro x
  induction x with
  | zero => exact .zero
  | top n => exact .top n
  | pop _ v z ih => exact .pop ih v z
  | @next A p h s t l ac e k ih =>
    obtain ⟨table,q⟩ := existsTable (rows A) s h p
    rw [← Engine.parentEq] at e
    rw [cut,← agrees (t.sound.1.domain.1 p (by omega)) e q]
    exact .step ih l ac e q k

theorem standardEmbedding (a : FromTable f A) : Std A := (algorithm.mp a).sound.1

theorem equalVariants : FromTable short A ↔ FromTable long A := by
  rw [algorithm,algorithm,sameDomain]

#print axioms agrees
#print axioms coordinates
#print axioms algorithm
#print axioms standardEmbedding
#print axioms equalVariants
end IHMS2.Bashicu
