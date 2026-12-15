import IHMS2Bounds.InteriorCopy
namespace IHMS2.Diagonal
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc Sill
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}
variable {P Q : Matrix → Prop} {f : Matrix → Matrix}

theorem localAbove (m : Local P T f) (std : ∀ U, P U → Std U) (a : earlier A T) :
    ¬MatLT (f A) A := by
  induction A using orderWF.induction with
  | h A ih =>
    intro l
    obtain ⟨p,k⟩ := m.hit A a
    have d := std _ p
    exact ih (f A) ⟨d,l⟩ ⟨d,k⟩ (m.up _ _ ⟨d,k⟩ a l)

theorem localCofinal (m : Local P T f) (std : ∀ U, P U → Std U) (g : Tree T)
    (w : 1 < T.length) (a : earlier A T) :
    ∃ D, P D ∧ MatLT A D ∧ MatLT D T := by
  have b := localAbove m std a
  have k : earlier (A ++ [zero]) T := ⟨addZero a.1,addBelow g w a.2⟩
  have v := m.up _ _ a k (extend _ _ (by simp))
  refine ⟨_,(m.hit _ k).1,?_,(m.hit _ k).2⟩
  rcases (matTri _ _).resolve_left b with e|e
  · rwa [e] at v
  exact matTrans e v

theorem nestAbove (x : Index X) (a : Std A) : ∃ T, Nest X T ∧ MatLT A T := by
  have g := railSpec a (by decide : 0 < 2)
  have q : earlier A (rail 2 A) := ⟨a,railAbove a⟩
  obtain ⟨T,r,l,_⟩ := localCofinal (mountMap x g) (fun _ v => v.tree.std) g.tree (by
      simp [summit,numberedLength]) q
  exact ⟨T,r,l⟩

theorem nextKey (x : Index X) : Index (X ++ [ones 1]) := by
  refine ⟨(treeNext x.1).1,?_⟩
  intro c m j w
  rcases List.mem_append.mp m with u|u
  · exact x.2 c u j w
  obtain rfl := List.mem_singleton.mp u
  simp [ones,show ¬j < 1 by omega]

theorem nextActive (X) :
    Active 0 (fun j => rows (X ++ [ones 1]) j X.length) := by
  have e : (fun j => rows (X ++ [ones 1]) j X.length) = ones 1 := by
    funext j;exact postRows X [ones 1] j 0
  rw [e]
  exact ⟨by decide,fun j w => by simp [ones,show ¬j < 1 by omega]⟩

theorem supplyAt (x : Index X) (std : ∀ {T}, P T → Tree T)
    (c : Closed P) (m : ∀ U, Nest X U → P U) : Supply P := by
  refine ⟨std,?_⟩
  intro A a
  have y := nextKey x
  obtain ⟨_,⟨V,v,_,q,rfl⟩,l⟩ := nestAbove y a
  have sz : (X ++ [ones 1]).length = X.length+1 := by simp
  have z := nextActive X
  have g := mountedHinge v ⟨y.1.std.domain.1,y.2⟩ sz z q
  have st := stableAt y sz z x.1 (extend _ _ (by simp)) c m V
  rw [mountedApex V sz z] at l st
  exact ⟨_,_,g,z.1,l,st⟩

theorem strongAt (s : Supply P) (c : Closed P) (m : ∀ U, Nest X U → P U)
    (y : Index B) (l : B.length = p+1) (act : Active 0 (fun j => rows B j p))
    (x : Tree X) (lt : MatLT X B) (v : Single V) (q : Std (mount V B)) :
    Strong P (mount V B) := by
  have st := stableAt y l act x lt c m V
  rw [mountedApex V l act] at st ⊢
  exact strongHinge s (mountedHinge v ⟨y.1.std.domain.1,y.2⟩ l act q) act.1 st

#print axioms supplyAt
#print axioms strongAt
end IHMS2.Diagonal
