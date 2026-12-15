import IHMS2Bounds.CrestDiagonal
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}

def Ordinary (M : Rows) (p : Nat) :=
  ∀ h s, Site M h s p → ¬Loses (trace M s) (trace M p)

theorem Ordinary.good (a : Ordinary M p) : GoodAt M p := by
  intro h s site r c low
  apply a h s site
  rcases Nat.lt_or_eq_of_le c.mem.le with l|l
  · have pos : 0 < h := Nat.pos_of_ne_zero (fun z => Nat.ne_of_lt l (c.base z))
    have t := site.below.right (c.pass pos r c.mem (Nat.le_refl _) l)
    exact t.trans low
  rwa [← l]

theorem layout (g : Mountain M p) (e : dad M h p = some s) :
    Layout (roll M h p s) h s (p-s) s := by
  have m := ordinaryRoot e
  have b := rolled g e m
  have o : Unchanged M (roll M h p s) h p :=
    ⟨b.pre.flip, fun _ low => (b.below _ low).symm⟩
  have inc : M h p = roll M h p s h p + 1 := by
    rw [b.upper _ (Nat.le_refl _)]
    exact zeroDelta (g.canon h) e m.1
  have same : TailEq (roll M h p s) h s p := by
    intro j v;rw [b.upper _ (by omega),b.pre _ (dadPath e).2]
  have t := raiseSite o inc g e same
  refine ⟨rollValid g e m,rolling g e m,?_,?_⟩
  · rwa [Nat.add_sub_of_le (Nat.le_of_lt (dadPath e).2)]
  rw [Nat.add_sub_of_le (Nat.le_of_lt (dadPath e).2)]
  exact t.near.1

theorem extendLayout (w : Layout M h s d s) (orig : ∀ x, x < s+d → Ordinary M x)
    (p : Nat) : Ordinary M p := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    rcases Nat.lt_trichotomy p (s+d) with l|l|l
    · exact orig p l
    · subst p
      intro j u site
      obtain ⟨rfl,rfl⟩ := w.site.unique site
      rw [w.ins.traceBase];exact Loses.irrefl _
    have pos := w.ins.pos
    obtain ⟨x,eq⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ p)
    rw [Nat.add_comm] at eq
    subst p
    intro j u site
    obtain ⟨q,t,rfl⟩ := w.pullSite (by omega : s < x) site
    rw [w.ins.shiftTrace (by omega : s ≤ x),sentLoss w.ins]
    exact ih x (by omega) j q t

#print axioms Ordinary.good
#print axioms layout
#print axioms extendLayout
end IHMS2.Bashicu
