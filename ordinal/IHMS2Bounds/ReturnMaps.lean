import IHMS2Bounds.ReturnLower
namespace IHMS2.Ridge
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

def Nest (B T : Matrix) := ∃ V, Single V ∧ 0 < V.length ∧ Std T ∧ T = mount V B
def Index (B : Matrix) := Tree B ∧ Below 2 B

theorem Nest.tree (r : Nest B T) : Tree T := by
  obtain ⟨V,v,b,z,rfl⟩ := r
  exact ⟨z,List.ne_nil_of_length_pos (by rw [mountLen];omega),singleMount v B⟩

def replica (V B X : Matrix) (p : Nat) (A : Matrix) :=
  mount (graft (mount V (cols (rows B) 0 p)) (rows B 0 p+1) (A++[zero])) X

theorem lowerMap (v : Single V) (y : Index B) (l : B.length = p+1)
    (act : Active 0 (fun j => rows B j p)) (top : Std (mount V B))
    (x : Tree X) (lt : MatLT X B) : Local (Nest X) (mount V B) (replica V B X p) := by
  have q := mountedHinge v ⟨y.1.std.domain.1,y.2⟩ l act top
  have w := mountedApex V l act
  have edge : 1 < rows B 0 p+1 := Nat.succ_lt_succ act.1
  obtain ⟨c,L,rfl⟩ := List.exists_cons_of_ne_nil x.ne
  have low : Hill.bump (ones 2) c 0 < rows B 0 p+1 := by
    have t : c 0 = 0 := starts x.std.domain.1 0
    simpa [Hill.bump,ones,t] using edge
  constructor
  · intro A a
    have b : MatLT (A++[zero]) (mount V B) := by
      rw [w] at a ⊢
      exact addBelow q.tree (by rw [apexLen];have := q.pos;omega) a.2
    have z := lowerChild v y.1 y.2 l act top x.std lt (addZero a.1) (by simp) b
    rw [w] at b
    have r := q.single (addZero a.1) b
    refine ⟨⟨_,r.single,List.length_pos_iff.mpr r.ne,z,rfl⟩,?_⟩
    conv => rhs;rw [w]
    exact tailBelow _ low (plusWord (ones 2) L) (addZero a.1)
  intro A D _ _ m
  exact tailUp _ low (plusWord (ones 2) L) (nextIncreasing m)

#print axioms lowerMap
end IHMS2.Ridge
