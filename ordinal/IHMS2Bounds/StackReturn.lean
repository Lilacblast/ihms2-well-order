import IHMS2Bounds.StackPeak
namespace IHMS2.Arc
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

def beforeStack (n : Nat) (V B : Matrix) (p : Nat) :=
  stack (n+1) V (cols (rows B) 0 p)

def insideStack (n : Nat) (V B : Matrix) (p : Nat) (A : Matrix) :=
  joinV (beforeStack n V B p) (clip n (rising B p)) A

theorem clearedStack (v : Tree D) (y : Tree B) (valid : Valid (n+1) B)
    (l : B.length = p+1) (act : Active h (fun j => rows B j p)) (low : h < n)
    (z : Std (shelf (n+1) D B p (clip n (rising B p)))) (x : Std X) (lt : MatLT X B) :
    Std (stack (n+1) D X) := by
  have m := valid.1 p (by omega)
  obtain ⟨r,f⟩ := pickExists (m.canon h) act.1
  obtain ⟨s,o,e,d⟩ := f
  have f : IsPicked (rows B) h p r := ⟨s,o,e,d⟩
  have step := Public.FS.expand l (.copy _ _ _ act e f (k:=X.length))
  have more := step.beyond x lt valid.1 ⟨_,valid.bound⟩ ⟨_,l,h,act.1⟩ (Nat.le_refl _)
  have m' := (show Move B _ from ⟨y.ne,_,step⟩).valid valid
  have h' := List.length_pos_iff.mpr v.ne
  have ss := stackLower v.single h' valid l act e f z low X.length
  exact stackDown v.single h' m' ss x (matAsym more)

theorem lowStack (v : Filled n V) (y : Tree B) (u : Below (n+1) B)
    (l : B.length = p+1) (act : Active h (fun j => rows B j p)) (low : h < n)
    (top : Std (stack (n+1) V B)) (x : Std X) (lt : MatLT X B)
    (a : Std A) (ne : A ≠ []) (w : MatLT A (stack (n+1) V B)) :
    Std (stack (n+1) (insideStack n V B p A) X) := by
  have valid : Valid (n+1) B := ⟨y.std.domain.1,u⟩
  have k := lowPeak v y u l act low top
  rw [asPeak V valid l act low] at w
  have b : 0 < p := Nat.lt_of_lt_of_le act.1 (positionBound valid.1 (by omega) h)
  have t : 2 ≤ clip n (rising B p) 0 := by
    simpa [clip,rising,show 0<n by omega] using Nat.succ_le_succ (y.single p b (by omega))
  have z := copyStack (initTree y l b) k t a ne w
  have vs : Single (insideStack n V B p A) := k.single A
  have h' : 0 < (insideStack n V B p A).length := by
    simp [insideStack,beforeStack,stack,joinV];omega
  exact clearedStack ⟨k.standard a w,List.ne_nil_of_length_pos h',vs⟩ y valid l act low z x lt

theorem vectorTail {c : Col} (z : c 0 < v 0) (D : Matrix) (l : MatLT A B) :
    MatLT (plusWord v A ++ c::D) (plusWord v B ++ c::D) := by
  induction l with
  | shorter =>
    apply MatLT.first
    exact ⟨0,fun j l => by omega,Nat.lt_of_lt_of_le z (Nat.le_add_left _ _)⟩
  | first q =>
    obtain ⟨j,e,w⟩ := q
    exact .first ⟨j,fun i a => congrArg (· + v i) (e i a),Nat.add_lt_add_right w _⟩
  | rest _ ih => exact .rest ih

theorem vectorTailUp {c : Col} (V) (z : c 0 < v 0) (D : Matrix) (l : MatLT A B) :
    MatLT (joinV V v A ++ c::D) (joinV V v B ++ c::D) := by
  rw [joinV,joinV,List.append_assoc,List.append_assoc,samePre]
  exact vectorTail z D l

theorem vectorTailBelow {c : Col} (g : Peak V n v) (z : c 0 < v 0)
    (D : Matrix) (a : Std A) : MatLT (joinV V v A ++ c::D) (peak V n v) := by
  rw [joinV,peak,List.append_assoc,samePre]
  cases A with
  | nil => exact .first ⟨0,fun _ b => by omega,by simpa [crest,g.depth] using z⟩
  | cons c cs =>
    have x : c = zero := funext (starts a.domain.1)
    subst c
    apply MatLT.first
    change ColLT (Hill.bump v zero) (crest n v)
    exact ⟨n,fun j b => by simp [Hill.bump,zero,crest,b],
      by simp [Hill.bump,zero,crest,ones,g.rim.clear _ (Nat.le_refl _)]⟩

#print axioms lowStack
end IHMS2.Arc
