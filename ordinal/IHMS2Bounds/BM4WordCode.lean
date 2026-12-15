import Std

namespace IHMS2.WordCode

def encode : List Nat → Nat
  | [] => 0
  | a :: xs => 2 ^ a * (2 * encode xs + 1)

def incHead : List Nat → List Nat
  | [] => []
  | a :: xs => (a + 1) :: xs

def decode : Nat → List Nat
  | 0 => []
  | n + 1 =>
      if (n + 1) % 2 = 1 then
        0 :: decode ((n + 1) / 2)
      else
        incHead (decode ((n + 1) / 2))
termination_by n => n
decreasing_by
  all_goals
    have hlt := Nat.div_lt_self (n := n + 1) (k := 2) (by omega) (by omega)
    exact hlt

theorem encode_incHead {xs : List Nat} (h : xs ≠ []) :
    encode (incHead xs) = 2 * encode xs := by
  cases xs with
  | nil => exact (h rfl).elim
  | cons a xs =>
    simp [incHead, encode, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm,
      Nat.mul_comm]

theorem decode_odd (m : Nat) : decode (2 * m + 1) = 0 :: decode m := by
  have hdiv : (2 * m + 1) / 2 = m := by omega
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  simp [decode, hdiv, hmod]

theorem decode_even_succ (m : Nat) :
    decode (2 * m + 2) = incHead (decode (m + 1)) := by
  have hdiv : (2 * m + 2) / 2 = m + 1 := by omega
  have hmod : (2 * m + 2) % 2 = 0 := by omega
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega]
  rw [decode]
  rw [hmod, hdiv]
  simp

theorem decode_even {k : Nat} (hk : 0 < k) :
    decode (2 * k) = incHead (decode k) := by
  cases k with
  | zero => omega
  | succ m =>
    simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      decode_even_succ m

theorem decode_pow_odd (a m : Nat) :
    decode (2 ^ a * (2 * m + 1)) = a :: decode m := by
  induction a with
  | zero =>
    simpa using decode_odd m
  | succ a ih =>
    have hk : 0 < 2 ^ a * (2 * m + 1) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    have harg :
        2 ^ (Nat.succ a) * (2 * m + 1) =
          2 * (2 ^ a * (2 * m + 1)) := by
      rw [Nat.pow_succ]
      simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [harg, decode_even hk, ih]
    rfl

theorem decode_encode (xs : List Nat) : decode (encode xs) = xs := by
  induction xs with
  | nil => simp [encode, decode]
  | cons a xs ih =>
    simpa [encode, ih] using decode_pow_odd a (encode xs)

theorem encode_decode (n : Nat) : encode (decode n) = n := by
  refine Nat.strongRecOn n ?_
  intro n ih
  cases n with
  | zero => simp [decode, encode]
  | succ k =>
    have hhalf : (k + 1) / 2 < k + 1 :=
      Nat.div_lt_self (by omega) (by omega)
    have hdecomp := Nat.div_add_mod (k + 1) 2
    by_cases hodd : (k + 1) % 2 = 1
    · have hrepr : 2 * ((k + 1) / 2) + 1 = k + 1 := by
        omega
      rw [decode, if_pos hodd]
      simp only [encode]
      rw [ih ((k + 1) / 2) hhalf]
      omega
    · have heven : (k + 1) % 2 = 0 := by
        have hmod := Nat.mod_lt (k + 1) (by omega : 0 < 2)
        omega
      have hrepr : 2 * ((k + 1) / 2) = k + 1 := by
        omega
      have hpos : 0 < (k + 1) / 2 := by
        omega
      have hnonempty : decode ((k + 1) / 2) ≠ [] := by
        intro hnil
        have hzero : encode (decode ((k + 1) / 2)) = 0 := by
          simp [hnil, encode]
        have henc := ih ((k + 1) / 2) hhalf
        rw [hzero] at henc
        omega
      rw [decode, if_neg hodd, encode_incHead hnonempty,
        ih ((k + 1) / 2) hhalf]
      omega

#print axioms decode_encode
#print axioms encode_decode

#guard encode [] == 0
#guard encode [0] == 1
#guard encode [1] == 2
#guard encode [0, 1, 2] == 37
#guard decode 0 == []
#guard decode 37 == [0, 1, 2]

end IHMS2.WordCode
