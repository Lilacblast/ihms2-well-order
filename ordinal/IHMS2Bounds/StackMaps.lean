import IHMS2Bounds.StackReturn
namespace IHMS2.Arc
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

def Planted (n : Nat) (B T : Matrix) :=
  ∃ V, Filled n V ∧ 0 < V.length ∧ Std T ∧ T = stack (n+1) V B

def Sized (n : Nat) (B : Matrix) := Tree B ∧ Below (n+1) B

theorem Planted.tree (r : Planted n B T) (d : 0 < n) : Tree T := by
  obtain ⟨V,v,b,z,rfl⟩ := r
  exact ⟨z,List.ne_nil_of_length_pos (by rw [stackLen];omega),
    fun i a l => stackFilled v B i a l 0 d⟩

def stackedCopy (n : Nat) (V B X : Matrix) (p : Nat) (A : Matrix) :=
  stack (n+1) (insideStack n V B p (A++[zero])) X

theorem lowMap (v : Filled n V) (y : Sized n B) (l : B.length = p+1)
    (act : Active h (fun j => rows B j p)) (low : h < n)
    (top : Std (stack (n+1) V B)) (x : Tree X) (lt : MatLT X B) :
    Local (Planted n X) (stack (n+1) V B) (stackedCopy n V B X p) := by
  have q := lowPeak v y.1 y.2 l act low top
  have valid : Valid (n+1) B := ⟨y.1.std.domain.1,y.2⟩
  have edge := asPeak V valid l act low
  have b : 0 < p := Nat.lt_of_lt_of_le act.1 (positionBound valid.1 (by omega) h)
  obtain ⟨c,L,rfl⟩ := List.exists_cons_of_ne_nil x.ne
  have z : Hill.bump (ones (n+1)) c 0 < clip n (rising B p) 0 := by
    have t : c 0 = 0 := starts x.std.domain.1 0
    simp [Hill.bump,ones,t,clip,rising,show 0<n by omega]
    exact y.1.single p b (by omega)
  constructor
  · intro A a
    have len : 1 < (stack (n+1) V B).length := by rw [stackLen];omega
    have tree : Tree (stack (n+1) V B) :=
      ⟨top,List.ne_nil_of_length_pos (by omega),
        fun i u k => stackFilled v B i u k 0 (by omega)⟩
    have d := addBelow tree len a.2
    have m := lowStack v y.1 y.2 l act low top x.std lt (addZero a.1) (by simp) d
    refine ⟨⟨_,q.filled _,?_,m,rfl⟩,?_⟩
    · simp [joinV];omega
    conv => rhs;rw [edge]
    exact vectorTailBelow q z (plusWord (ones (n+1)) L) (addZero a.1)
  intro A D _ _ m
  exact vectorTailUp _ z (plusWord (ones (n+1)) L) (nextIncreasing m)

#print axioms lowMap
end IHMS2.Arc
