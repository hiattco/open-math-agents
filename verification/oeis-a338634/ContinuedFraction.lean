import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic

/-!
# Coefficient parity for OEIS A338634

The integer coefficient recursion here is the one in the submitted statement.
The denominator identities and uniqueness theorem verify that it represents
the stated continued fraction. Reducing the first nested denominator modulo
two gives the equation A² = A + X, which determines the positive odd indices.

Source: https://oeis.org/A338634
-/

open PowerSeries
open scoped PowerSeries

namespace OMA.S_oeis_a338634


/-- The coefficient of x^n in the reciprocal of the jth nested denominator. -/
def invTailCoeff (n j : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | d + 1 => ∑ i : Fin (d + 1), invTailCoeff i.val j *
      (((j : ℤ) + 2)^4 * invTailCoeff (d - i.val) (j + 1) - invTailCoeff (d - i.val) 0)
termination_by n
decreasing_by all_goals omega

/-- Coefficients of the generating function A = 1 + x U_0. -/
def a : ℕ → ℤ
  | 0 => 1
  | n + 1 => invTailCoeff n 0

noncomputable def B (j : ℕ) : ℤ⟦X⟧ := mk (fun n => invTailCoeff n j)
noncomputable def A : ℤ⟦X⟧ := 1 + X * B 0
noncomputable def D (j : ℕ) : ℤ⟦X⟧ := A - X * C (((j : ℤ)+2)^4) * B (j+1)

theorem b_recurrence (j : ℕ) :
    B j = 1 + X * (B j * (C (((j : ℤ)+2)^4) * B (j+1) - B 0)) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [B, invTailCoeff]
  | succ n =>
    simp only [B, coeff_mk, map_add, coeff_one, Nat.succ_ne_zero, if_false,
      zero_add, coeff_succ_X_mul]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [invTailCoeff]
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range.mp hi, dite_true, map_sub, coeff_C_mul, coeff_mk]

theorem tail_inverse (j : ℕ) : B j * D j = 1 := by
  have h := b_recurrence j
  unfold D A
  linear_combination (norm := ring) h

theorem A_eq_series : A = mk a := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [A, a]
  | succ n => simp [A, B, a]

theorem outer_identity : (A - 1) * D 0 = X := by
  calc
    _ = X * (B 0 * D 0) := by unfold A; ring
    _ = X := by rw [tail_inverse]; simp

theorem denominator_identity (j : ℕ) :
    (A - D j) * D (j+1) = C (((j:ℤ)+2)^4) * X := by
  calc
    _ = C (((j:ℤ)+2)^4) * X * (B (j+1) * D (j+1)) := by unfold D; ring
    _ = _ := by rw [tail_inverse]; simp

theorem unique_inverse_tails {U : ℕ → ℤ⟦X⟧}
    (hu : ∀ j, U j = 1 + X * (U j * (C (((j:ℤ)+2)^4) * U (j+1) - U 0))) :
    U = B := by
  have hcoeff (n : ℕ) : ∀ j, coeff n (U j) = invTailCoeff n j := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro j
      cases n with
      | zero =>
        have eq := congrArg (coeff 0) (hu j)
        simpa only [map_add, coeff_zero_one, coeff_zero_X_mul, add_zero, invTailCoeff] using eq
      | succ n =>
        have eq := congrArg (coeff (n+1)) (hu j)
        simp only [map_add, coeff_one, Nat.succ_ne_zero, if_false, zero_add, coeff_succ_X_mul] at eq
        rw [eq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, invTailCoeff, Finset.sum_fin_eq_sum_range]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hj' : n - i < n+1 := by omega
        simp only [hi', dite_true, map_sub, coeff_C_mul, ih i hi', ih (n-i) hj']
  funext j
  exact PowerSeries.ext fun n => by simpa only [B, coeff_mk] using hcoeff n j

/-- Any invertible denominator family satisfying the original cleared
continued-fraction equations has the same generating function. -/
theorem unique_continued_fraction (F : ℤ⟦X⟧) (U T : ℕ → ℤ⟦X⟧)
    (inv : ∀ j, U j * T j = 1) (outer : (F-1) * T 0 = X)
    (tails : ∀ j, (F-T j) * T (j+1) = C (((j:ℤ)+2)^4) * X) :
    F = A := by
  have root : F = 1 + X * U 0 := by
    calc F = 1 + (F - 1) * (U 0 * T 0) := by rw [inv]; ring
         _ = 1 + ((F - 1) * T 0) * U 0 := by ring
         _ = _ := by rw [outer]
  have step (j : ℕ) : T j = F - C (((j:ℤ)+2)^4) * X * U (j+1) := by
    calc T j = F - (F-T j) * (U (j+1) * T (j+1)) := by rw [inv]; ring
         _ = F - ((F-T j) * T (j+1)) * U (j+1) := by ring
         _ = _ := by rw [tails]
  have same : U = B := by
    apply unique_inverse_tails
    intro j
    have hj := inv j
    rw [step, root] at hj
    linear_combination (norm := ring) hj
  rw [root, same]
  rfl

end OMA.S_oeis_a338634

namespace PowerSeriesParity

open Finset PowerSeries

private theorem convolution (a : ℕ → ZMod 2) (n : ℕ) :
    ∑ p ∈ antidiagonal n, a p.1 * a p.2 = if n % 2 = 0 then a (n/2) else 0 := by
  let S := antidiagonal n
  let P (p : ℕ × ℕ) := p.1 = p.2
  let F (p : ℕ × ℕ) := a p.1 * a p.2
  have horbit : ∑ x ∈ S.filter (fun p => ¬ P p), F x = 0 := by
    apply sum_involution (fun p _ => p.swap)
    · rintro ⟨x,y⟩ _
      change a x*a y + a y*a x = 0
      rw [mul_comm (a y) (a x)]
      exact (by decide : ∀ c : ZMod 2, c+c=0) _
    · rintro ⟨x,y⟩ h _ he
      exact (mem_filter.mp h).2 ((congrArg Prod.fst he).symm)
    · rintro ⟨x,y⟩ _
      rfl
    · rintro ⟨x,y⟩ h
      obtain ⟨hm,hn⟩ := mem_filter.mp h
      apply mem_filter.mpr
      refine ⟨?_,Ne.symm hn⟩
      exact mem_antidiagonal.mpr ((add_comm y x).trans (mem_antidiagonal.mp hm))
  change ∑ p ∈ S, F p = _
  rw [← sum_filter_add_sum_filter_not S P F, horbit, add_zero]
  by_cases he : n%2=0
  · have hS : S.filter P = {(n/2,n/2)} := by
      ext ⟨x,y⟩
      simp [S,P,Finset.mem_antidiagonal, Prod.mk.injEq]
      omega
    rw [hS, sum_singleton, if_pos he]
    exact (by decide : ∀ c : ZMod 2, c*c=c) _
  · have hS : S.filter P = ∅ := by
      ext ⟨x,y⟩
      simp [S,P,Finset.mem_antidiagonal]
      omega
    simp [hS,he]

theorem coeff_square (A : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (A^2) = if n % 2 = 0 then coeff (n/2) A else 0 := by
  rw [pow_two, coeff_mul]
  exact convolution (fun j => coeff j A) n

/-- The positive support of any characteristic-two solution to A²=A+X. -/
theorem positive_support {A : PowerSeries (ZMod 2)} (h : A^2 = A+X) {n : ℕ} (hn : 0 < n) :
    coeff n A = 1 ↔ ∃ k : ℕ, n = 2^k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hc := congrArg (coeff n (R := ZMod 2)) h
    rw [coeff_square,map_add,coeff_X] at hc
    by_cases h1 : n = 1
    · subst n
      simp at hc
      exact ⟨fun _ => ⟨0,rfl⟩,fun _ => (by decide : ∀ z : ZMod 2, 0=z+1 → z=1) _ hc⟩
    by_cases he : n%2=0
    · simp [he,h1] at hc
      rw [← hc, ih (n/2) (by omega) (by omega)]
      constructor
      · rintro ⟨k,hk⟩
        exact ⟨k+1,by rw [pow_succ,← hk]; omega⟩
      · rintro ⟨k,hk⟩
        cases k with
        | zero => exact (h1 (by simpa using hk)).elim
        | succ k =>
          refine ⟨k,?_⟩
          rw [pow_succ] at hk
          omega
    · simp [he,h1] at hc
      constructor
      · intro hodd
        have : (0 : ZMod 2) = 1 := hc.trans hodd
        exact zero_ne_one this |>.elim
      · rintro ⟨k,hk⟩
        cases k with
        | zero => exact (h1 (by simpa using hk)).elim
        | succ k =>
          rw [pow_succ] at hk
          omega

theorem odd_coeff_iff {A : PowerSeries ℤ}
    (h : (PowerSeries.map (Int.castRingHom (ZMod 2)) A)^2 =
      (PowerSeries.map (Int.castRingHom (ZMod 2)) A) + X)
    {n : ℕ} (hn : 0 < n) : Odd (coeff n A) ↔ ∃ k : ℕ, n = 2^k := by
  rw [← ZMod.intCast_eq_one_iff_odd]
  simpa only [coeff_map,Int.coe_castRingHom] using positive_support h hn

theorem odd_coeff_of_modEq {A : PowerSeries ℤ}
    (h : ∀ n, coeff n (A^2) ≡ coeff n (A+X) [ZMOD 2]) {n : ℕ} (hn : 0 < n) :
    Odd (coeff n A) ↔ ∃ k : ℕ, n = 2^k := by
  let f := PowerSeries.map (Int.castRingHom (ZMod 2))
  have he : f (A^2) = f (A+X) := by
    ext m
    exact (ZMod.intCast_eq_intCast_iff ..).mpr (h m)
  apply odd_coeff_iff _ hn
  simpa [f] using he


end PowerSeriesParity

namespace OMA.S_oeis_a338634
open PowerSeries

theorem parity_of_continued_fraction : ∀ n : ℕ, 0 < n → (Odd (a n) ↔ ∃ k : ℕ, n = 2 ^ k) := by
  let f := PowerSeries.map (Int.castRingHom (ZMod 2))
  have hzero : (Int.castRingHom (ZMod 2)) ((((0 : ℕ) : ℤ)+2)^4) = 0 := by decide
  have hd : f (D 0) = f A := by
    unfold D f
    rw [map_sub, map_mul, map_mul, PowerSeries.map_C, hzero, map_zero, mul_zero, zero_mul, sub_zero]
  have hrel := congrArg f outer_identity
  change f ((A - 1) * D 0) = f X at hrel
  rw [map_mul, map_sub, map_one, hd] at hrel
  have hX : f X = X := PowerSeries.map_X _
  rw [hX] at hrel
  have hpoly : (f A)^2 = f A + X := by linear_combination hrel
  intro n hn
  have hg := PowerSeriesParity.odd_coeff_iff hpoly hn
  simpa only [A_eq_series, coeff_mk] using hg

end OMA.S_oeis_a338634
