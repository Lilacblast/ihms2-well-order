import IHMS2Bounds.SingleTrial

namespace IHMS2.Certificate
open Columns Copies Spine
variable {M N Y : Rows} {L R T S : Matrix} {p n k i j b s r d t x y h u w m : Nat}
open Engine
variable {a : Data}

def accept (a : Data) : Bool := validate a && (failure a).isNone

theorem acceptIff :
    accept a = true ↔ Public.Standard (some (Engine.read a)) := by
  rw [accept,Bool.and_eq_true,validateIff,Option.isNone_iff_eq_none,standardTests]
  exact ⟨fun ⟨g,t⟩ => ⟨g,⟨_,readBelow _⟩,(failureNone g).mp t⟩,
    fun ⟨g,_,t⟩ => ⟨g,(failureNone g).mpr t⟩⟩

def isStandard : Option Data → Bool
  | none => true
  | some a => accept a

theorem isStandardIff (A : Option Data) :
    isStandard A = true ↔ Public.Standard (decode A) := by
  cases A
  · exact iff_of_true rfl .limit
  exact acceptIff

theorem acceptReach (A : Option Data) (t : Proper A) :
    isStandard A = true ↔ ∃ X, Reach X ∧ canonical X = canonical A := by
  rw [isStandardIff,reachIff]
  exact ⟨fun ⟨X,b,e⟩ => ⟨X,b,(canonicalEq b.domain.1 t).mpr e⟩,
    fun ⟨X,b,e⟩ => ⟨X,b,(canonicalEq b.domain.1 t).mp e⟩⟩

theorem failureSpec (g : Legal (Engine.read a)) (e : failure a = some p) :
    p < (Engine.read a).length ∧ ¬Pass (Engine.read a) p ∧
    ∀ i, i < p → Pass (Engine.read a) i := by
  unfold failure at e
  obtain ⟨bad,xs,ys,eq,f⟩ := List.find?_eq_some_iff_append.mp e
  have mem : p ∈ List.range (Engine.read a).length := by rw [eq];simp
  have l := List.mem_range.mp mem
  refine ⟨l,?_,?_⟩
  · intro t
    rw [(tryColumnIff (readBelow a) l (g p l)).mpr t] at bad;contradiction
  intro i b
  have u := Nat.lt_trans b l
  have r := List.mem_range.mpr u
  have pw := List.pairwise_lt_range (n:=(Engine.read a).length)
  rw [eq,List.pairwise_append,List.pairwise_cons] at pw
  rw [eq,List.mem_append,List.mem_cons] at r
  have m := r.resolve_right (fun x => x.elim (Nat.ne_of_lt b)
    (fun t => Nat.lt_asymm b (pw.2.1.1 _ t)))
  apply (tryColumnIff (readBelow a) u (g i u)).mp
  simpa using f i m

theorem failedSite (g : Legal (Engine.read a)) (e : failure a = some p) :
    ∃ h s, seek (rows (Engine.read a)) (width a) p = some (h,s) ∧
      Site (rows (Engine.read a)) h s p ∧ ¬Hit (Engine.read a) p h := by
  obtain ⟨l,t,_⟩ := failureSpec g e
  cases eq : seek (rows (Engine.read a)) (width a) p with
  | none =>
    apply False.elim; apply t
    rw [← tryColumnIff (readBelow a) l (g _ l),tryColumn,eq]
  | some hs =>
    obtain ⟨h,s⟩ := hs
    have q := (seekIff (readBelow a) l).mp eq
    refine ⟨h,s,rfl,q,?_⟩
    intro d
    exact t ((passIff l (g _ l)).mpr (fun _ _ z => (siteUnique q z).1 ▸ d))

#print axioms acceptIff
#print axioms acceptReach
#print axioms failureSpec
#print axioms failedSite
end IHMS2.Certificate
