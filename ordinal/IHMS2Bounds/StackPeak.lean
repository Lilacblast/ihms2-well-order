import IHMS2Bounds.WidePeak
namespace IHMS2.Arc
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem stackFilled (f : Filled n V) (A) : Filled n (stack (n+1) V A) := by
  intro i b l j u
  rcases Nat.lt_or_ge i V.length with w|w
  · rw [stack,joinV,preRows w];exact f _ b w _ u
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le w
  rw [stackLen] at l
  rw [stackRow _ (by omega)]
  simp [ones,show j < n+1 by omega]

theorem stackPeak (d : 0 < n) (f : Filled n V) (y : Tree B)
    (top : Std (peak (stack (n+1) V B) n (clip n v))) (pos : ∀ j, j < n → 0 < v j) :
    Peak (stack (n+1) V B) n (clip n v) := by
  have z := List.length_pos_iff.mpr y.ne
  have b : 0 < (stack (n+1) V B).length := by rw [stackLen];omega
  have fill := stackFilled f B
  have st := starts top.domain.1
  simp only [peak,preRows b] at st
  refine ⟨top,b,d,⟨⟨st,fill⟩,fun j e => by simp [clip,e,pos j e],
    fun j e => by simp [clip,Nat.not_lt_of_ge e],?_⟩⟩
  intro i t l _ vis
  rw [stackLen] at l
  rcases Nat.lt_or_ge i V.length with a|a
  · have q := vis (V.length+0) a (by rw [stackLen];omega)
    rw [stackRow V z,starts y.std.domain.1] at q
    have u := fill i t (by rwa [stackLen]) 0 d
    simp [ones] at q
    omega
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [stackRow _ (by omega)]
  simp [ones]

theorem asPeak (V) (a : Valid (n+1) B) (l : B.length = p+1)
    (act : Active h (fun j => rows B j p)) (low : h < n) :
    stack (n+1) V B = peak (stack (n+1) V (cols (rows B) 0 p)) n (clip n (rising B p)) := by
  rw [stackClip V a l,shelf,peak]
  congr 2
  funext j
  rcases Nat.lt_trichotomy j n with b|rfl|b
  · simp [clip,crest,b,show j<n+1 by omega]
  · simp [clip,crest,ones,rising,act.2 _ low]
  simp [clip,crest,ones,show ¬ j<n+1 by omega,show ¬j<n by omega]

theorem initTree (y : Tree B) (l : B.length = p+1) (b : 0 < p) :
    Tree (cols (rows B) 0 p) := by
  have tc := colsOfLength l
  rw [colsEnd] at tc
  exact ⟨takeStd y.std ⟨_,tc⟩,List.ne_nil_of_length_pos (by rw [colsSize];omega),
    y.single.pre ⟨_,tc⟩⟩

theorem lowPeak (v : Filled n V) (y : Tree B) (u : Below (n+1) B)
    (l : B.length = p+1) (act : Active h (fun j => rows B j p)) (low : h < n)
    (top : Std (stack (n+1) V B)) :
    Peak (stack (n+1) V (cols (rows B) 0 p)) n (clip n (rising B p)) := by
  have valid : Valid (n+1) B := ⟨y.std.domain.1,u⟩
  rw [asPeak V valid l act low] at top
  have b : 0 < p := Nat.lt_of_lt_of_le act.1 (positionBound valid.1 (by omega) h)
  exact stackPeak (by omega) v (initTree y l b) top (fun _ _ => Nat.succ_pos _)

#print axioms lowPeak
end IHMS2.Arc
