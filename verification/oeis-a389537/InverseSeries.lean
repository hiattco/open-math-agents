import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.ModEq

/-!
# Coefficients of the inverse of x − x² + x⁴ − x⁸ + ⋯ modulo four

The OEIS A389537 series is the compositional inverse of R. The first section
proves that it also satisfies the functional equation A(A(x)−x)=A(x)² in the
OEIS title. The remaining sections prove the conjecture for every n greater
than two by constructing the inverse of R modulo four and comparing its
coefficients with the integer inverse.

Source: https://oeis.org/A389537
-/

open PowerSeries
open scoped PowerSeries

namespace OMA.S_oeis_a389537

/-- The coefficient at n in x−x²+x⁴−x⁸+⋯. -/
def r (n : ℕ) : ℤ :=
  if n = 2 ^ n.log2 then (-1 : ℤ) ^ n.log2 else 0

noncomputable def R : ℤ⟦X⟧ := mk r

/-- The compositional inverse of R, whose linear coefficient is one. -/
noncomputable def A : ℤ⟦X⟧ := R.substInvOfIsUnit (by
  rw [R, coeff_mk, show r 1 = 1 by decide +kernel]
  exact isUnit_one)

noncomputable def a (n : ℕ) : ℤ := coeff n A

theorem R_linear : coeff 1 R = 1 := by rw [R, coeff_mk]; decide +kernel

theorem R_constant : constantCoeff R = 0 := by
  rw [← coeff_zero_eq_constantCoeff, R, coeff_mk]
  decide +kernel

lemma r_even (n : ℕ) : r (2*n) = -r n := by
  by_cases hn : n = 0
  · subst n
    decide +kernel
  unfold r
  rw [Nat.log2_two_mul hn, pow_succ, Nat.mul_comm (2^n.log2) 2]
  simp only [Nat.mul_right_inj (by decide : (2 : ℕ) ≠ 0)]
  split <;> simp [pow_succ]

lemma r_odd {n : ℕ} (h : ¬ 2 ∣ n) (h1 : n ≠ 1) : r n = 0 := by
  unfold r
  split
  · rename_i he
    cases hk : n.log2 with
    | zero => rw [hk] at he; exact (h1 he).elim
    | succ k =>
      rw [hk, pow_succ] at he
      exact (h ⟨2^k,by omega⟩).elim
  · rfl

theorem A_after_R : A.subst R = X := R.subst_substInvOfIsUnit_left R_constant _
theorem R_after_A : R.subst A = X := R.subst_substInvOfIsUnit_right R_constant _
theorem A_constant : constantCoeff A = 0 := constantCoeff_substInvOfIsUnit _ _
theorem A_linear : coeff 1 A = 1 := by
  rw [A, coeff_one_substInvOfIsUnit]
  have h : IsUnit (coeff 1 R) := R_linear ▸ isUnit_one
  have hu : h.unit = 1 := Units.ext (by simpa only [IsUnit.unit_spec, Units.val_one] using R_linear)
  change (↑(h.unit⁻¹) : ℤ) = 1
  rw [hu]
  rfl

theorem R_equation : R.subst (X ^ 2) = X - R := by
  apply PowerSeries.ext
  intro n
  rw [coeff_subst_X_pow (by decide : (2:ℕ) ≠ 0), map_sub, coeff_X]
  by_cases h : 2 ∣ n
  · obtain ⟨k,rfl⟩ := h
    simp only [dvd_mul_right, if_true, Nat.mul_div_cancel_left _ (by decide : 0 < 2), R, coeff_mk, r_even]
    rw [if_neg (by omega : ¬ 2*k = 1)]
    simp
  · rw [if_neg h]
    by_cases hn : n = 1
    · subst n; simp [R_linear]
    · simp [hn,R,r_odd h hn]

private theorem title_of_inverse (A R : ℤ⟦X⟧)
    (A_constant : constantCoeff A = 0) (R_constant : constantCoeff R = 0)
    (R_equation : R.subst (X^2) = X - R)
    (R_after_A : R.subst A = X) (A_after_R : A.subst R = X) :
    A.subst (A-X) = A^2 := by
  have hA : HasSubst A := HasSubst.of_constantCoeff_zero' A_constant
  have hR : HasSubst R := HasSubst.of_constantCoeff_zero' R_constant
  have hA2 : HasSubst (A^2) := HasSubst.of_constantCoeff_zero' (by simp [A_constant])
  have hX2 : HasSubst ((X : ℤ⟦X⟧)^2) := HasSubst.X_pow (by decide : (2:ℕ) ≠ 0)
  have xA : (X : ℤ⟦X⟧).subst A = A := subst_X hA
  have x2A : ((X : ℤ⟦X⟧)^2).subst A = A^2 :=
    (subst_pow hA (X : ℤ⟦X⟧) 2).trans (congrArg (fun f : ℤ⟦X⟧ => f^2) xA)
  have mid : R.subst (A^2) = A-X := calc
    R.subst (A^2) = R.subst (((X : ℤ⟦X⟧)^2).subst A) :=
      congrArg (fun v : ℤ⟦X⟧ => R.subst v) x2A.symm
    _ = PowerSeries.subst A (R.subst ((X : ℤ⟦X⟧)^2)) := (subst_comp_subst_apply hX2 hA R).symm
    _ = (X-R).subst A := congrArg (fun f : ℤ⟦X⟧ => f.subst A) R_equation
    _ = A-X := (subst_sub hA X R).trans (congrArg₂ (· - ·) xA R_after_A)
  calc
    A.subst (A-X) = A.subst (R.subst (A^2)) := congrArg (fun v : ℤ⟦X⟧ => A.subst v) mid.symm
    _ = PowerSeries.subst (A^2) (A.subst R) := (subst_comp_subst_apply hR hA2 A).symm
    _ = (X : ℤ⟦X⟧).subst (A^2) := congrArg (fun f : ℤ⟦X⟧ => f.subst (A^2)) A_after_R
    _ = A^2 := subst_X hA2

theorem A_equation : A.subst (A-X) = A^2 :=
  title_of_inverse A R A_constant R_constant R_equation R_after_A A_after_R

end OMA.S_oeis_a389537

namespace DyadicPowerSeriesModFour

open PowerSeries Finset

abbrev S := PowerSeries (ZMod 4)
abbrev red : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

theorem four_zero : (4 : S) = 0 := by
  have h : (4 : ZMod 4) = 0 := by decide
  exact ((map_natCast (PowerSeries.C : ZMod 4 →+* S) 4).symm.trans
    (congrArg (PowerSeries.C : ZMod 4 →+* S) h)).trans (map_zero _)

private theorem lift {A B : S} (h : PowerSeries.map red A = PowerSeries.map red B) :
    ∃ T : S, A = B+2*T := by
  have lift_coeff : ∀ a b : ZMod 4, red a = red b → ∃ c : ZMod 4, a = b+2*c := by decide
  have hc (n : ℕ) : ∃ c : ZMod 4, coeff n A = coeff n B+2*c :=
    lift_coeff _ _ (congrArg (coeff n) h)
  choose c hc using hc
  refine ⟨mk c,?_⟩
  ext n
  rw [map_add,show (2 : S) = C (2 : ZMod 4) by exact (map_natCast (PowerSeries.C : ZMod 4 →+* S) 2).symm,coeff_C_mul,coeff_mk]
  exact hc n

private theorem square_of_lift {R : Type*} [CommRing R] (h4 : (4:R)=0) (x T : R) :
    (x + x^2 + 2*T)^2 = x^2 + 2*x^3 + x^4 := by
  linear_combination (x*T+x^2*T+T^2)*h4

private theorem square_model {R : Type*} [CommRing R] (h4 : (4:R)=0) (x : R) :
    (x^2+2*x^3+x^4)^2 = (x^2)^2 + 2*(x^2)^3 + (x^2)^4 := by
  linear_combination (x^5+x^6+x^7)*h4

/-- The dyadic powers above the first depend only on the reduction modulo two. -/
theorem dyadic_power {A : S} (h : PowerSeries.map red A = X + X^2) (k : ℕ) :
    A^(2^(k+1)) = X^(2^(k+1)) + 2*X^(3*2^k) + X^(2^(k+2)) := by
  obtain ⟨T,hT⟩ := lift (B := X+X^2) (by simpa using h)
  have model (j : ℕ) :
      A^(2^(j+1)) = (X^(2^j))^2 + 2*(X^(2^j))^3 + (X^(2^j))^4 := by
    induction j with
    | zero => simpa [hT] using square_of_lift four_zero (X : S) T
    | succ j ih =>
      rw [pow_succ (2 : ℕ) (j+1),pow_mul,ih,square_model four_zero]
      simp only [pow_succ 2 j,pow_mul]
  rw [model]
  simp only [← pow_mul,show 2^(k+1) = 2^k*2 by ring,show 2^(k+2) = 2^k*4 by ring,
    Nat.mul_comm 3 (2^k)]

private theorem sign_two (n : ℕ) : (-1 : S)^n * 2 = 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc
      _ = -((-1 : S)^n*2) := by ring
      _ = 2 := by rw [ih]; linear_combination -four_zero

/-- The endpoint is the sole high-degree term left by cancellation. -/
theorem alternating_sum {A : S} (h : PowerSeries.map red A = X+X^2) (n : ℕ) :
    ∑ j ∈ range n, (-1:S)^(j+1) * A^(2^(j+1)) =
      -X^2 + (-1:S)^n * X^(2^(n+1)) + 2*∑ j ∈ range n, X^(3*2^j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,ih,dyadic_power h n]
    have hs := sign_two (n+1)
    rw [pow_succ (-1:S) n] at hs ⊢
    linear_combination X^(3*2^n) * hs


end DyadicPowerSeriesModFour

namespace DyadicPowerSeriesModFour
open PowerSeries Finset
open scoped Classical

noncomputable def G : S := by
  classical
  exact mk (fun n => if ∃ j : ℕ, n = 3*2^j then 1 else 0)

noncomputable def B : S := X + X^2 + 2 * G

lemma coeff_G (n : ℕ) : coeff n G = if ∃ j : ℕ, n = 3*2^j then 1 else 0 := by
  classical
  simp [G]

lemma finite_g (n : ℕ) : coeff n (∑ j ∈ range n, (X:S)^(3*2^j)) = coeff n G := by
  classical
  rw [map_sum, coeff_G]
  simp only [coeff_X_pow]
  by_cases he : ∃ j : ℕ, n = 3*2^j
  · obtain ⟨k,hk⟩ := he
    rw [if_pos ⟨k,hk⟩, sum_eq_single k, if_pos hk]
    · intro j _ hj
      apply if_neg
      intro h
      have heq : (2:ℕ)^k = 2^j := by omega
      exact hj ((Nat.pow_right_injective (by decide : 2 ≤ 2) heq).symm)
    · intro h
      have hp := k.lt_two_pow_self
      exact (h (mem_range.mpr (by omega))).elim
  · rw [if_neg he]
    exact sum_eq_zero (fun j _ => if_neg (fun h => he ⟨j,h⟩))

lemma B_constant : constantCoeff B = 0 := by
  have hg : constantCoeff G = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_G]
    apply if_neg
    rintro ⟨j,h⟩
    have := Nat.two_pow_pos j
    omega
  simp [B,hg]

lemma B_reduces : PowerSeries.map red B = X + X^2 := by
  have htwo : (2 : PowerSeries (ZMod 2)) = 0 := by
    exact ((map_natCast (PowerSeries.C : ZMod 2 →+* _) 2).symm.trans
      (congrArg (PowerSeries.C : ZMod 2 →+* _) (by decide : (2 : ZMod 2) = 0))).trans (map_zero _)
  have hm : PowerSeries.map red (2:S) = 0 := (map_ofNat _ _).trans htwo
  simp [B, hm]

lemma candidate_sum_coeff (n : ℕ) :
    coeff n (∑ j ∈ range (n+1), (-1:S)^j * B^(2^j)) = coeff n (X:S) := by
  rw [sum_range_succ', alternating_sum B_reduces]
  simp only [pow_zero, one_mul, pow_one]
  have hh : coeff n ((-1:S)^n * X^(2^(n+1))) = 0 := by
    have h := (X_pow_dvd_iff.mp (show (X:S)^(2^(n+1)) ∣ (-1:S)^n * X^(2^(n+1)) from dvd_mul_left ..)) n
    exact h (by have := (n+1).lt_two_pow_self; omega)
  have htwo : (2:S) = C (2 : ZMod 4) := (map_natCast (PowerSeries.C : ZMod 4 →+* S) 2).symm
  rw [B, htwo]
  simp only [map_add,map_neg,coeff_C_mul,hh,finite_g]
  have h4 : (4:ZMod 4) = 0 := by decide
  linear_combination (coeff n G)*h4

end DyadicPowerSeriesModFour

open PowerSeries
open scoped PowerSeries

namespace A389537Coefficients

theorem finite_lacunary_subst {K : Type*} [CommRing K] (A F : K⟦X⟧)
    (hA : constantCoeff A = 0)
    (hF : ∀ m : ℕ, coeff m F = if m = 2^m.log2 then (-1 : K)^m.log2 else 0)
    (n : ℕ) :
    coeff n (subst A F) = ∑ j ∈ Finset.range (n+1), (-1 : K)^j * coeff n (A^(2^j)) := by
  classical
  rw [coeff_subst' (.of_constantCoeff_zero' hA)]
  let S := (Finset.range (n+1)).image (fun j : ℕ => 2^j)
  have hx : (X : K⟦X⟧) ∣ A := X_dvd_iff.mpr hA
  have hs : Function.support (fun m : ℕ => coeff m F • coeff n (A^m)) ⊆ (↑S : Set ℕ) := by
    intro m hm
    change coeff m F • coeff n (A^m) ≠ 0 at hm
    have hmn : m ≤ n := by
      by_contra! h
      have dv : (X : K⟦X⟧)^m ∣ A^m := pow_dvd_pow_of_dvd hx m
      have hz := X_pow_dvd_iff.mp dv n h
      exact hm (by rw [hz, smul_zero])
    have hmPow : m = 2^m.log2 := by
      by_contra h
      exact hm (by rw [hF, if_neg h, zero_smul])
    exact Finset.mem_image.mpr ⟨m.log2, Finset.mem_range.mpr (by have := Nat.log2_le_self m; omega), hmPow.symm⟩
  rw [finsum_eq_sum_of_support_subset _ hs]
  dsimp only [S]
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro j _
    simp [hF, Nat.log2_two_pow, smul_eq_mul]
  · intro i _ j _ he
    simpa only [Nat.log2_two_pow] using congrArg Nat.log2 he

end A389537Coefficients

namespace A389537Inverse

open PowerSeries

/-- For power series, a left inverse agrees with any right inverse. The inner
series is the first positional argument of `PowerSeries.subst`. -/
theorem inverse_unique {S : Type*} [CommRing S] {R A B : PowerSeries S}
    (hR : HasSubst R) (hB : HasSubst B)
    (hA : subst R A = X) (hCand : subst B R = X) : A = B := by
  calc
    A = subst (subst B R) A := by rw [hCand, X_subst]
    _ = subst B (subst R A) := (subst_comp_subst_apply hR hB A).symm
    _ = B := by rw [hA, subst_X hB]

/-- A candidate right inverse over a quotient or any target ring computes
the coefficients of a left inverse in the original ring. -/
theorem map_inverse_eq {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T)
    {R A : PowerSeries S} {B : PowerSeries T}
    (hR : constantCoeff R = 0) (hB : constantCoeff B = 0)
    (hA : subst R A = X) (hCand : subst B (map φ R) = X) : map φ A = B := by
  have hr : HasSubst R := HasSubst.of_constantCoeff_zero' hR
  have hr' : HasSubst (map φ R) := HasSubst.of_constantCoeff_zero' (by
    change φ (constantCoeff R) = 0
    rw [hR, map_zero])
  apply inverse_unique hr' (HasSubst.of_constantCoeff_zero' hB) _ hCand
  calc
    subst ((map φ) R) ((map φ) A) = (map φ) (subst R A) := (map_subst (h := φ) hr A).symm
    _ = X := by rw [hA, map_X]

/-- Integer coefficients of the left inverse modulo four are the
coefficients of the proposed right inverse over `ZMod 4`. -/
theorem coeff_mod_four {R A : PowerSeries ℤ} {B : PowerSeries (ZMod 4)}
    (hR : constantCoeff R = 0) (hB : constantCoeff B = 0)
    (hA : subst R A = X) (hCand : subst B (map (Int.castRingHom (ZMod 4)) R) = X)
    (n : ℕ) : ((coeff n A : ℤ) : ZMod 4) = coeff n B := by
  exact congrArg (coeff n) (map_inverse_eq (Int.castRingHom (ZMod 4)) hR hB hA hCand)

end A389537Inverse

open PowerSeries Finset
open scoped PowerSeries Classical
open OMA.S_oeis_a389537

namespace DyadicPowerSeriesModFour

theorem right_inverse_of_candidate_sum (hB : constantCoeff B = 0)
    (hsum : ∀ n : ℕ, coeff n (∑ j ∈ range (n+1), (-1:S)^j * B^(2^j)) = coeff n (X:S)) :
    subst B (map (Int.castRingHom (ZMod 4)) R) = (X:S) := by
  ext n
  rw [A389537Coefficients.finite_lacunary_subst B _ hB ?_ n]
  · rw [← hsum n, map_sum]
    apply sum_congr rfl
    intro j _
    have hc : C ((-1 : ZMod 4)^j) = (-1:S)^j := by rw [map_pow, map_neg, map_one]
    rw [← hc, coeff_C_mul]
  · intro m
    rw [coeff_map, R, coeff_mk, r]
    split <;> simp

theorem classify_of_candidate_sum (hB : constantCoeff B = 0)
    (hsum : ∀ n : ℕ, coeff n (∑ j ∈ range (n+1), (-1:S)^j * B^(2^j)) = coeff n (X:S)) :
    ∀ n : ℕ, 2 < n →
    ((∃ k : ℕ, n = 3 * 2 ^ k) → a n ≡ 2 [ZMOD 4]) ∧
    ((¬ ∃ k : ℕ, n = 3 * 2 ^ k) → 4 ∣ a n) := by
  have hR : constantCoeff R = 0 := by
    rw [← coeff_zero_eq_constantCoeff, R, coeff_mk]
    decide +kernel
  have hA : subst R A = X := R.subst_substInvOfIsUnit_left hR _
  have hC := right_inverse_of_candidate_sum hB hsum
  intro n hn
  have hv : ((a n : ℤ) : ZMod 4) = coeff n B := A389537Inverse.coeff_mod_four hR hB hA hC n
  have htwo : (2:S) = C (2:ZMod 4) := (map_natCast (PowerSeries.C : ZMod 4 →+* S) 2).symm
  rw [B, htwo, map_add, map_add, coeff_C_mul, coeff_X, coeff_X_pow, if_neg (by omega : n ≠ 1),
    if_neg (by omega : n ≠ 2), zero_add, zero_add, coeff_G] at hv
  constructor
  · intro he
    apply (ZMod.intCast_eq_intCast_iff (a n) 2 4).mp
    simpa [he] using hv
  · intro he
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (a n) 4).mp
    simpa [he] using hv

end DyadicPowerSeriesModFour

open OMA.S_oeis_a389537 in
theorem OMA.S_oeis_a389537.coefficient_congruence : ∀ n : ℕ, 2 < n →
    ((∃ k : ℕ, n = 3 * 2 ^ k) → a n ≡ 2 [ZMOD 4]) ∧
    ((¬ ∃ k : ℕ, n = 3 * 2 ^ k) → 4 ∣ a n) :=
  DyadicPowerSeriesModFour.classify_of_candidate_sum
    DyadicPowerSeriesModFour.B_constant DyadicPowerSeriesModFour.candidate_sum_coeff
