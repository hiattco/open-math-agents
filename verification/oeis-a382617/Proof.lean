import OMAStatements.S_oeis_a382617
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Steven Lee Benjamin's conjecture for OEIS A382617.
The denominator divides p⁴. Its possible exponents reduce the two claimed
solutions to a square identity and an exclusion between consecutive squares.
-/

open OMA.S_oeis_a382617

private theorem between_squares {a b : ℕ} (ha : 1 < a) (h : a + b ^ 2 = a ^ 2) : False := by
  have hlt : b < a := by
    by_contra! hle
    have hs := Nat.pow_le_pow_left hle 2
    omega
  zify at ha h hlt
  have hlow : (a : ℤ) - 1 < b := by
    by_contra! hle
    have hs := mul_self_le_mul_self (Int.natCast_nonneg b) hle
    nlinarith
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a382617.main := by
  intro m p hp hprime
  have hp2 := hprime.two_le
  have hm : m ≠ 0 := by rintro rfl; simp_all
  refine ⟨Nat.mul_pos (Nat.pos_of_ne_zero hm) hprime.pos, fun k => ?_⟩
  change (p ^ 2 + k ^ 2 ∣ p ^ 2 * k ^ 2) ↔ _
  constructor
  · intro hd
    have hsum : p ^ 2 + k ^ 2 ∣ p ^ 4 + p ^ 2 * k ^ 2 := ⟨p ^ 2, by ring⟩
    have hdiv : p ^ 2 + k ^ 2 ∣ p ^ 4 := by
      simpa using Nat.dvd_sub hsum hd
    obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow hprime).mp hdiv
    have hstrict : p < p ^ 2 := by nlinarith [Nat.mul_le_mul_right p hp2]
    interval_cases j
    · norm_num at he
      omega
    · simp only [pow_one] at he
      omega
    · left
      have : k ^ 2 = 0 := by omega
      simpa using this
    · right
      have heq : k ^ 2 = (m * p) ^ 2 := by
        rw [pow_succ p 2] at he
        nlinarith only [he, congrArg (fun x : ℕ => p ^ 2 * x) hp]
      exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp heq
    · exfalso
      apply between_squares (a := p^2) (b := k) (by omega)
      simpa only [← pow_mul] using he
  · rintro (rfl | rfl)
    · simp
    · refine ⟨m ^ 2 * p, ?_⟩
      rw [hp]
      ring
