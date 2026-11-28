import OMAStatements.S_oeis_a338634
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

namespace OMA.S_oeis_a338634.ParityProof

open Finset

private def conv (b : ℕ → ZMod 2) (s n : ℕ) : ZMod 2 :=
  ∑ i ∈ range (n + 1), b (s + i) * b (s + (n - i))

private theorem conv_shrink (b : ℕ → ZMod 2) (s n : ℕ) :
    conv b s (n + 2) = conv b (s + 1) n := by
  unfold conv
  rw [sum_range_succ, sum_range_succ' _ (n + 1)]
  simp only [Nat.sub_self, Nat.sub_zero, Nat.add_zero]
  rw [mul_comm (b (s + (n + 2))) (b s), add_assoc, CharTwo.add_self_eq_zero, add_zero]
  apply sum_congr rfl
  intro i hi
  have h : i < n + 1 := mem_range.mp hi
  congr 2 <;> omega

private theorem square_mod_two : ∀ x : ZMod 2, x * x = x := by decide

private theorem conv_even (b : ℕ → ZMod 2) (s m : ℕ) :
    conv b s (2 * m) = b (s + m) := by
  induction m generalizing s with
  | zero => simp [conv, square_mod_two]
  | succ m ih =>
    rw [Nat.mul_succ, conv_shrink, ih]
    congr 1
    omega

private theorem conv_odd (b : ℕ → ZMod 2) (s m : ℕ) :
    conv b s (2 * m + 1) = 0 := by
  induction m generalizing s with
  | zero =>
    simp only [Nat.mul_zero, conv, sum_range_succ, sum_range_zero, zero_add,
      Nat.sub_zero, Nat.add_zero, Nat.sub_self]
    rw [mul_comm (b (s + 1)) (b s), CharTwo.add_self_eq_zero]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, conv_shrink, ih]

private def b (n : ℕ) : ZMod 2 := invTailCoeff n 0

private theorem b_succ (d : ℕ) : b (d + 1) = conv b 0 d := by
  unfold b conv
  rw [invTailCoeff]
  push_cast
  simp only [zero_add]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp [show (16 : ZMod 2) = 0 by decide, CharTwo.neg_eq]

private theorem b_binary (n : ℕ) : b n = 1 ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have hzero : b 0 = 1 := by simp [b, invTailCoeff]
      exact ⟨fun _ => ⟨0, rfl⟩, fun _ => hzero⟩
    | succ d =>
      rw [b_succ]
      rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
      · obtain rfl : d = 2*m := by omega
        rw [conv_even, zero_add, ih m (by omega)]
        constructor
        · rintro ⟨k, hk⟩
          exact ⟨k + 1, by rw [pow_succ, ← hk]; omega⟩
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk
          | succ k =>
            exact ⟨k, by rw [pow_succ] at hk; omega⟩
      · obtain rfl : d = 2*m + 1 := by omega
        rw [conv_odd]
        constructor
        · intro hz
          exact False.elim (zero_ne_one hz)
        · rintro ⟨k, hk⟩
          exfalso
          cases k with
          | zero => simp at hk
          | succ k => rw [pow_succ] at hk; omega

theorem parity_solution : ∀ n : ℕ, 0 < n → (Odd (a n) ↔ ∃ k : ℕ, n = 2 ^ k) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    change Odd (invTailCoeff n 0) ↔ _
    rw [Int.odd_iff, ← b_binary n]
    symm
    simpa [b, Int.ModEq] using (ZMod.intCast_eq_intCast_iff (invTailCoeff n 0) 1 2)

end OMA.S_oeis_a338634.ParityProof

theorem OMA.solution : type_of% @OMA.S_oeis_a338634.main :=
  OMA.S_oeis_a338634.ParityProof.parity_solution
