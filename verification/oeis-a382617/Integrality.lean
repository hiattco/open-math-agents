import Mathlib.Data.Rat.Lemmas

namespace A382617Audit

theorem quotient_integral_iff_dvd (a b : ℕ) (hb : b ≠ 0) :
    (∃ z : ℤ, (z : ℚ) = (a : ℚ) / b) ↔ b ∣ a := by
  rw [← Rat.den_div_natCast_eq_one_iff a b hb]
  constructor
  · rintro ⟨z, hz⟩
    rw [← hz, Rat.den_intCast]
  · intro h
    exact ⟨_, Rat.coe_int_num_of_den_eq_one h⟩

theorem a070304_integral_iff_dvd (p k : ℕ) (hp : 0 < p) :
    (∃ z : ℤ, (z : ℚ) = (p : ℚ)^2 * (k : ℚ)^2 / ((p : ℚ)^2 + (k : ℚ)^2)) ↔
      p^2 + k^2 ∣ p^2 * k^2 := by
  have hmul : ((p^2 * k^2 : ℕ) : ℚ) = (p : ℚ)^2 * (k : ℚ)^2 :=
    (Rat.natCast_mul _ _).trans (congrArg₂ (· * ·) (Rat.natCast_pow _ _) (Rat.natCast_pow _ _))
  have hadd : ((p^2 + k^2 : ℕ) : ℚ) = (p : ℚ)^2 + (k : ℚ)^2 :=
    (Rat.natCast_add _ _).trans (congrArg₂ (· + ·) (Rat.natCast_pow _ _) (Rat.natCast_pow _ _))
  rw [← hmul, ← hadd]
  exact quotient_integral_iff_dvd _ _ (Nat.ne_of_gt (Nat.add_pos_left (Nat.pow_pos hp) _))

#print axioms a070304_integral_iff_dvd

end A382617Audit
