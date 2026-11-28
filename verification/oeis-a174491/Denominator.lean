import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.NumberTheory.Padics.PadicVal.Defs
import Mathlib.Data.Nat.Prime.Basic


namespace OMA.S_oeis_a174491
open PowerSeries

noncomputable def logSeries : PowerSeries ℚ :=
  mk fun m => if m = 0 then 0 else 1 / ((m : ℚ) * 2 ^ (m ^ 2))

noncomputable def expSeries : PowerSeries ℚ := (PowerSeries.exp ℚ).subst logSeries

end OMA.S_oeis_a174491

/-! The exact denominator formula is due to earlier work recorded in OEIS
A174491. Lien-Hung Su treats this series in Theorem 3.2. TrureTuring contributor
ElonSG formalized the complete result in PR 27027. This project-format proof
combines a port of TrureTuring and AINTLIB's local integrality argument with
a coefficient recurrence, a direct calculation of the 2-adic valuation, and
an Euler congruence at each odd prime. Full port attribution and license follow.

OEIS: https://oeis.org/A174491
Prior Lean result: https://github.com/the-omega-institute/trureturing/pull/27027
-/

/-!
Local integrality and formal exponentials for the A174491 proof, adapted from
The Omega Institute's TrureTuring contributors. Loning (@loning) introduced
DoldExponentialIntegrality in commit c9d00abc8ef0f91d35c3bab0a0f309340dcf9477.
ElonSG (@ElonSG) submitted the subsequent A174491 application in PR #27027.
This port uses the following revision of the supporting modules:
https://github.com/the-omega-institute/trureturing/tree/5695ac6e6f0d4721038cf78008163c32eda843a8 .
Paul D. Hanna posed the exact denominator question.
Su Lien-Hung subsequently proved a more general formula in Theorem 3.2
of https://doi.org/10.5281/zenodo.23940708 .

The local-integrality and Dieudonné–Dwork portions of DoldExponentialIntegrality
are adapted from the AINTLIB contributors, https://github.com/CBirkbeck/AINTLIB/tree/1e63feb21e2dd9e54908d14c9c07058eff3ff1d4 .
Both source projects publish these files under Apache License 2.0.

This port extracts the local integrality argument and its three power-series
helpers. It promotes two private declarations to ordinary theorems for use in
a separate file, narrows the Mathlib imports, and backports the elementary
valuation and exponential derivative arguments to Lean 4.33.1. The original Dwork source is at
https://github.com/the-omega-institute/trureturing/blob/5695ac6e6f0d4721038cf78008163c32eda843a8/D5/S1/Recurrence/Algebraic/DoldExponentialIntegrality.lean .

The AINTLIB source files are RIntegralPredicate.lean and DieudonneDworkCriterion.lean
in projects/FltRegularBernoulli/BernoulliRegular/Reflection/ResidueSymbol/Furtwaengler/DieudonneDwork.
TrureTuring's note credits the AINTLIB contributors for rationals integral at
a prime, reduction modulo a prime, and the inductive Dwork criterion.
The complete Apache License 2.0 below applies to both source projects.
-/



/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 The Omega Institute

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.


-/


section
open PowerSeries Finset


-- Extracted from CubicFifteenSubstitutionParity.lean.
namespace D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity


theorem prime_power_subst (p : ℕ) [Fact p.Prime]
    (f : PowerSeries (ZMod p)) : f ^ p = f.subst (X ^ p) := by
  have h := MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod p)
    p (NeZero.ne p) (f := f)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
  exact h.symm.trans (PowerSeries.expand_apply p (NeZero.ne p) f)


end D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity


-- Extracted from LinearExponentDyadicSupport.lean.
namespace D5.S1.Recurrence.LinearRows.LinearExponentDyadicSupport


variable {R : Type*} [CommRing R]

def Agree (n : ℕ) (F G : PowerSeries R) : Prop := ∀ k < n, coeff k F = coeff k G

private theorem agree_iff (n : ℕ) (F G : PowerSeries R) :
    Agree n F G ↔ (X : PowerSeries R)^n ∣ F-G := by
  simp [Agree, X_pow_dvd_iff, map_sub, sub_eq_zero]

private theorem agree_pow {n : ℕ} {F G : PowerSeries R} (h : Agree n F G) (e : ℕ) :
    Agree n (F^e) (G^e) :=
  (agree_iff _ _ _).mpr (((agree_iff _ _ _).mp h).trans (sub_dvd_pow_sub_pow F G e))

private theorem leading_mul {n : ℕ} {U : PowerSeries R} (h : X ^ n ∣ U) (V : PowerSeries R) :
    coeff n (U*V) = coeff n U * constantCoeff V := by
  obtain ⟨W,rfl⟩ := h
  have hc (T : PowerSeries R) : coeff n (X^n*T) = constantCoeff T := by
    simpa only [zero_add, coeff_zero_eq_constantCoeff] using coeff_X_pow_mul T n 0
  rw [mul_assoc, hc, hc, map_mul]

theorem pow_change {n : ℕ} {F G : PowerSeries R}
    (hF : constantCoeff F = 1) (hG : constantCoeff G = 1) (h : Agree n F G) (e : ℕ) :
    coeff n (F^e) - coeff n (G^e) = (e : R)*(coeff n F - coeff n G) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have he : F^(e+1)-G^(e+1) = (F^e-G^e)*F + (F-G)*G^e := by ring
    rw [← map_sub, he, map_add, leading_mul ((agree_iff _ _ _).mp (agree_pow h e)),
      leading_mul ((agree_iff _ _ _).mp h)]
    simp only [map_sub, map_pow, hF, hG, one_pow, mul_one, ih, Nat.cast_add, Nat.cast_one]
    ring


end D5.S1.Recurrence.LinearRows.LinearExponentDyadicSupport


-- Extracted from ParametricExponentialSquareCongruence.lean.
namespace D5.S1.Recurrence.Residue.ParametricExponentialSquareCongruence


theorem linear_ode_unique (F G H : PowerSeries ℚ)
    (h0 : coeff 0 F = coeff 0 G)
    (hF : PowerSeries.derivative (R := ℚ) F = H * F) (hG : PowerSeries.derivative (R := ℚ) G = H * G) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h0
    | succ n =>
      have hs : coeff n (H * F) = coeff n (H * G) := by
        rw [coeff_mul, coeff_mul]
        apply sum_congr rfl
        intro ij hij
        have hij' := Finset.mem_antidiagonal.mp hij
        rw [ih ij.2 (by omega)]
      have hf := congrArg (coeff n) hF
      have hg := congrArg (coeff n) hG
      rw [coeff_derivative] at hf hg
      have hnq : (n : ℚ) + 1 ≠ 0 := by positivity
      exact mul_right_cancel₀ hnq (hf.trans (hs.trans hg.symm))


end D5.S1.Recurrence.Residue.ParametricExponentialSquareCongruence


end

-- Extracted from DoldExponentialIntegrality.lean.


noncomputable section

namespace D5.S1.Recurrence.Algebraic.DoldExponentialIntegrality

def IsRIntegralRat (r : ℕ) (q : ℚ) : Prop := (q.den : ℕ).Coprime r

theorem IsRIntegralRat.zero (r : ℕ) : IsRIntegralRat r 0 := by
  simp [IsRIntegralRat]

theorem IsRIntegralRat.one_coprime (r : ℕ) : IsRIntegralRat r 1 := by
  simp [IsRIntegralRat]

theorem IsRIntegralRat.add {r : ℕ} {q₁ q₂ : ℚ}
    (h₁ : IsRIntegralRat r q₁) (h₂ : IsRIntegralRat r q₂) :
    IsRIntegralRat r (q₁ + q₂) := by
  simp only [IsRIntegralRat] at h₁ h₂ ⊢
  exact (h₁.mul_left h₂).coprime_dvd_left (Rat.add_den_dvd q₁ q₂)

theorem IsRIntegralRat.neg {r : ℕ} {q : ℚ} (h : IsRIntegralRat r q) :
    IsRIntegralRat r (-q) := by
  simp only [IsRIntegralRat] at h ⊢
  rwa [Rat.neg_den]

private theorem IsRIntegralRat.sub {r : ℕ} {q₁ q₂ : ℚ}
    (h₁ : IsRIntegralRat r q₁) (h₂ : IsRIntegralRat r q₂) :
    IsRIntegralRat r (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

theorem IsRIntegralRat.mul_coprime {r : ℕ} {q₁ q₂ : ℚ}
    (h₁ : IsRIntegralRat r q₁) (h₂ : IsRIntegralRat r q₂) :
    IsRIntegralRat r (q₁ * q₂) := by
  simp only [IsRIntegralRat] at h₁ h₂ ⊢
  exact (h₁.mul_left h₂).coprime_dvd_left (Rat.mul_den_dvd q₁ q₂)

private theorem IsRIntegralRat.sum {r : ℕ} {ι : Type*} {s : Finset ι} {f : ι → ℚ}
    (hf : ∀ i ∈ s, IsRIntegralRat r (f i)) : IsRIntegralRat r (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => IsRIntegralRat.add) (IsRIntegralRat.zero r) hf

namespace IsRIntegralRat

private noncomputable def toZMod {r : ℕ} (q : ℚ) (_h : IsRIntegralRat r q) : ZMod r :=
  (q.num : ZMod r) * (q.den : ZMod r)⁻¹

@[simp]
private theorem toZMod_zero (r : ℕ) : toZMod (r := r) 0 (IsRIntegralRat.zero r) = 0 := by
  simp [toZMod]

@[simp]
private theorem toZMod_one (r : ℕ) : toZMod (r := r) 1 (IsRIntegralRat.one_coprime r) = 1 := by
  simp [toZMod]

private theorem isUnit_den_zmod {r : ℕ} (q : ℚ) (h : IsRIntegralRat r q) :
    IsUnit (q.den : ZMod r) :=
  (ZMod.isUnit_iff_coprime q.den r).mpr h

private theorem den_mul_toZMod {r : ℕ} (q : ℚ) (h : IsRIntegralRat r q) :
    (q.den : ZMod r) * toZMod q h = (q.num : ZMod r) := by
  simp only [toZMod]
  calc
    (q.den : ZMod r) * ((q.num : ZMod r) * (q.den : ZMod r)⁻¹)
        = (q.num : ZMod r) * ((q.den : ZMod r) * (q.den : ZMod r)⁻¹) := by ring
    _ = (q.num : ZMod r) := by rw [ZMod.coe_mul_inv_eq_one q.den h, mul_one]

private theorem toZMod_eq_of_den_mul_eq {r : ℕ} {q : ℚ} (h : IsRIntegralRat r q)
    {x : ZMod r} (hx : (q.den : ZMod r) * x = (q.num : ZMod r)) :
    x = toZMod q h :=
  (isUnit_den_zmod q h).mul_left_cancel (by rw [hx, den_mul_toZMod])

private theorem toZMod_add {r : ℕ} {q₁ q₂ : ℚ}
    (h₁ : IsRIntegralRat r q₁) (h₂ : IsRIntegralRat r q₂) :
    toZMod (q₁ + q₂) (h₁.add h₂) = toZMod q₁ h₁ + toZMod q₂ h₂ := by
  let d₁ : ZMod r := q₁.den
  let d₂ : ZMod r := q₂.den
  let D : ZMod r := (q₁ + q₂).den
  let n₁ : ZMod r := q₁.num
  let n₂ : ZMod r := q₂.num
  let N : ZMod r := (q₁ + q₂).num
  let x₁ : ZMod r := toZMod q₁ h₁
  let x₂ : ZMod r := toZMod q₂ h₂
  have hden₁ : d₁ * x₁ = n₁ := by
    simpa [d₁, x₁, n₁] using den_mul_toZMod q₁ h₁
  have hden₂ : d₂ * x₂ = n₂ := by
    simpa [d₂, x₂, n₂] using den_mul_toZMod q₂ h₂
  have hcross : N * d₁ * d₂ = (n₁ * d₂ + n₂ * d₁) * D := by
    simpa [N, d₁, d₂, n₁, n₂, D, mul_assoc] using
      (congrArg (fun z : ℤ => (z : ZMod r)) (Rat.add_num_den' q₁ q₂))
  symm
  refine toZMod_eq_of_den_mul_eq (h₁.add h₂) ?_
  change D * (x₁ + x₂) = N
  have hunit : IsUnit (d₁ * d₂) := by
    simpa [d₁, d₂] using IsUnit.mul (isUnit_den_zmod q₁ h₁) (isUnit_den_zmod q₂ h₂)
  exact hunit.mul_left_cancel <| by
    calc
      (d₁ * d₂) * (D * (x₁ + x₂))
          = ((d₁ * x₁) * d₂ + (d₂ * x₂) * d₁) * D := by ring
      _ = (n₁ * d₂ + n₂ * d₁) * D := by rw [hden₁, hden₂]
      _ = N * (d₁ * d₂) := by rw [← hcross]; ring
      _ = (d₁ * d₂) * N := by ring

private theorem toZMod_neg {r : ℕ} {q : ℚ} (h : IsRIntegralRat r q) :
    toZMod (-q) h.neg = -toZMod q h := by
  simp [toZMod]

private theorem toZMod_sub {r : ℕ} {q₁ q₂ : ℚ}
    (h₁ : IsRIntegralRat r q₁) (h₂ : IsRIntegralRat r q₂) :
    toZMod (q₁ - q₂) (h₁.sub h₂) = toZMod q₁ h₁ - toZMod q₂ h₂ := by
  simpa [sub_eq_add_neg, toZMod_neg h₂] using toZMod_add h₁ h₂.neg

private theorem toZMod_mul {r : ℕ} {q₁ q₂ : ℚ}
    (h₁ : IsRIntegralRat r q₁) (h₂ : IsRIntegralRat r q₂) :
    toZMod (q₁ * q₂) (h₁.mul_coprime h₂) = toZMod q₁ h₁ * toZMod q₂ h₂ := by
  let d₁ : ZMod r := q₁.den
  let d₂ : ZMod r := q₂.den
  let D : ZMod r := (q₁ * q₂).den
  let n₁ : ZMod r := q₁.num
  let n₂ : ZMod r := q₂.num
  let N : ZMod r := (q₁ * q₂).num
  let x₁ : ZMod r := toZMod q₁ h₁
  let x₂ : ZMod r := toZMod q₂ h₂
  have hden₁ : d₁ * x₁ = n₁ := by
    simpa [d₁, x₁, n₁] using den_mul_toZMod q₁ h₁
  have hden₂ : d₂ * x₂ = n₂ := by
    simpa [d₂, x₂, n₂] using den_mul_toZMod q₂ h₂
  have hcross : N * d₁ * d₂ = (n₁ * n₂) * D := by
    simpa [N, d₁, d₂, n₁, n₂, D, mul_assoc] using
      (congrArg (fun z : ℤ => (z : ZMod r)) (Rat.mul_num_den' q₁ q₂))
  symm
  refine toZMod_eq_of_den_mul_eq (h₁.mul_coprime h₂) ?_
  change D * (x₁ * x₂) = N
  have hunit : IsUnit (d₁ * d₂) := by
    simpa [d₁, d₂] using IsUnit.mul (isUnit_den_zmod q₁ h₁) (isUnit_den_zmod q₂ h₂)
  exact hunit.mul_left_cancel <| by
    calc
      (d₁ * d₂) * (D * (x₁ * x₂))
          = ((d₁ * x₁) * (d₂ * x₂)) * D := by ring
      _ = (n₁ * n₂) * D := by rw [hden₁, hden₂]
      _ = N * (d₁ * d₂) := by rw [← hcross]; ring
      _ = (d₁ * d₂) * N := by ring

private theorem toZMod_finset_sum {r : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → ℚ) (hf : ∀ i ∈ s, IsRIntegralRat r (f i))
    (hsum : IsRIntegralRat r (Finset.sum s f)) :
    toZMod (Finset.sum s f) hsum =
      Finset.sum s (fun i => ((f i).num : ZMod r) * ((f i).den : ZMod r)⁻¹) := by
  classical
  revert hf hsum
  refine Finset.induction_on s ?empty ?insert
  · intro _ _
    simp [toZMod]
  · intro a s ha ih hf hsum
    have hfa : IsRIntegralRat r (f a) := hf a (by simp [ha])
    have hfs : ∀ i ∈ s, IsRIntegralRat r (f i) := fun i hi =>
      hf i (Finset.mem_insert_of_mem hi)
    have hsum_s : IsRIntegralRat r (Finset.sum s f) := IsRIntegralRat.sum hfs
    calc
      toZMod (Finset.sum (insert a s) f) hsum
          = toZMod (f a + Finset.sum s f) (hfa.add hsum_s) := by
            simp [toZMod, Finset.sum_insert ha]
      _ = toZMod (f a) hfa + toZMod (Finset.sum s f) hsum_s := by
            rw [toZMod_add hfa hsum_s]
      _ = Finset.sum (insert a s)
          (fun i => ((f i).num : ZMod r) * ((f i).den : ZMod r)⁻¹) := by
            rw [ih hfs hsum_s, Finset.sum_insert ha]
            rfl

private theorem exists_eq_natCast_mul_of_toZMod_eq_zero {r : ℕ} {q : ℚ}
    (h : IsRIntegralRat r q) (hz : toZMod q h = 0) :
    ∃ q' : ℚ, IsRIntegralRat r q' ∧ q = (r : ℚ) * q' := by
  have hnum_zmod : (q.num : ZMod r) = 0 := by
    rw [← den_mul_toZMod q h, hz, mul_zero]
  have hnum_dvd : (r : ℤ) ∣ q.num := by
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd q.num r).mp hnum_zmod
  rcases hnum_dvd with ⟨k, hk⟩
  refine ⟨Rat.divInt k (q.den : ℤ), ?_, ?_⟩
  · unfold IsRIntegralRat
    refine Nat.Coprime.coprime_dvd_left ?_ h
    have hden_dvd_int : (((Rat.divInt k (q.den : ℤ)).den : ℕ) : ℤ) ∣ (q.den : ℤ) :=
      Rat.den_dvd k (q.den : ℤ)
    exact Int.natCast_dvd_natCast.mp hden_dvd_int
  · calc
      q = Rat.divInt q.num (q.den : ℤ) := (Rat.num_divInt_den q).symm
      _ = Rat.divInt ((r : ℤ) * k) (q.den : ℤ) := by rw [hk]
      _ = (r : ℚ) * Rat.divInt k (q.den : ℤ) := by
        rw [Rat.divInt_eq_div, Rat.divInt_eq_div]
        push_cast
        ring

end IsRIntegralRat

private theorem powerSeries_expand_zmod {p : ℕ} [Fact p.Prime] (F : PowerSeries (ZMod p)) :
    PowerSeries.expand p ((Fact.out : Nat.Prime p).ne_zero) F = F ^ p := by
  exact (PowerSeries.expand_apply p (Fact.out : Nat.Prime p).ne_zero F).trans
    (D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity.prime_power_subst p F).symm

def IsRIntegralPS (r : ℕ) (F : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, IsRIntegralRat r ((PowerSeries.coeff (R := ℚ) n) F)

private theorem IsRIntegralPS.one (r : ℕ) : IsRIntegralPS r 1 := fun n => by
  rw [PowerSeries.coeff_one]
  by_cases h : n = 0
  · simp [h, IsRIntegralRat.one_coprime]
  · simp [h, IsRIntegralRat.zero]

private theorem IsRIntegralPS.sub {r : ℕ} {F G : PowerSeries ℚ}
    (hF : IsRIntegralPS r F) (hG : IsRIntegralPS r G) :
    IsRIntegralPS r (F - G) := fun n => by
  rw [map_sub]
  exact (hF n).sub (hG n)

private theorem IsRIntegralPS.mul {r : ℕ} {F G : PowerSeries ℚ}
    (hF : IsRIntegralPS r F) (hG : IsRIntegralPS r G) :
    IsRIntegralPS r (F * G) := fun n => by
  rw [PowerSeries.coeff_mul]


  exact IsRIntegralRat.sum fun ⟨i, j⟩ _ => (hF i).mul_coprime (hG j)

theorem IsRIntegralPS.pow {r : ℕ} {F : PowerSeries ℚ} (hF : IsRIntegralPS r F)
    (k : ℕ) : IsRIntegralPS r (F ^ k) := by
  induction k with
  | zero => simpa using IsRIntegralPS.one r
  | succ k ih => rw [pow_succ]; exact ih.mul hF

private theorem IsRIntegralPS.subst_X_pow {r k : ℕ} (hk : k ≠ 0) {F : PowerSeries ℚ}
    (hF : IsRIntegralPS r F) :
    IsRIntegralPS r (PowerSeries.subst (PowerSeries.X ^ k) F) := fun n => by
  rw [PowerSeries.coeff_subst_X_pow (R := ℚ) (S := ℚ) hk F n]
  by_cases hkn : k ∣ n
  · simp [hkn, hF (n / k)]
  · simp [hkn, IsRIntegralRat.zero]
private def IsRMultipleIntegralPS (r : ℕ) (F : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, ∃ q : ℚ, IsRIntegralRat r q ∧
    (PowerSeries.coeff (R := ℚ) n) F = (r : ℚ) * q

namespace IsRMultipleIntegralPS

private theorem coeff_mul_left_multiple_pos_right_integral_lt {r n : ℕ} {F G : PowerSeries ℚ}
    (hF0 : (PowerSeries.coeff (R := ℚ) 0) F = 0)
    (hFpos : ∀ i : ℕ, 1 ≤ i →
      ∃ q : ℚ, IsRIntegralRat r q ∧
        (PowerSeries.coeff (R := ℚ) i) F = (r : ℚ) * q)
    (hGlt : ∀ j : ℕ, j < n →
      IsRIntegralRat r ((PowerSeries.coeff (R := ℚ) j) G)) :
    ∃ q : ℚ, IsRIntegralRat r q ∧
      (PowerSeries.coeff (R := ℚ) n) (F * G) = (r : ℚ) * q := by
  classical
  let s : Finset (ℕ × ℕ) := Finset.antidiagonal n
  let qTerm : ℕ × ℕ → ℚ := fun p =>
    if hp0 : p.1 = 0 then 0
    else
      (hFpos p.1 (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hp0))).choose *
        (PowerSeries.coeff (R := ℚ) p.2) G
  refine ⟨Finset.sum s qTerm, ?_, ?_⟩
  · refine IsRIntegralRat.sum fun p hp => ?_
    by_cases hp0 : p.1 = 0
    · rw [dif_pos hp0]
      exact IsRIntegralRat.zero r
    · have hp1pos : 0 < p.1 := Nat.pos_of_ne_zero hp0
      have hp2lt : p.2 < n := by
        have hsum : p.1 + p.2 = n := by
          exact List.Nat.mem_antidiagonal.mp hp
        rw [← hsum]
        exact Nat.lt_add_of_pos_left hp1pos
      rw [dif_neg hp0]
      exact ((hFpos p.1 (Nat.succ_le_of_lt hp1pos)).choose_spec.1).mul_coprime
        (hGlt p.2 hp2lt)
  · calc
      (PowerSeries.coeff (R := ℚ) n) (F * G)
          = Finset.sum s (fun p =>
              (PowerSeries.coeff (R := ℚ) p.1) F *
                (PowerSeries.coeff (R := ℚ) p.2) G) := by
            simp [s, PowerSeries.coeff_mul]
      _ = Finset.sum s (fun p => (r : ℚ) * qTerm p) := by
            apply Finset.sum_congr rfl
            intro p hp
            by_cases hp0 : p.1 = 0
            · dsimp [qTerm]
              rw [dif_pos hp0]
              simp [hp0, hF0]
            · have hp1pos : 0 < p.1 := Nat.pos_of_ne_zero hp0
              have hcoeff :=
                (hFpos p.1 (Nat.succ_le_of_lt hp1pos)).choose_spec.2
              dsimp [qTerm]
              rw [dif_neg hp0]
              calc
                (PowerSeries.coeff (R := ℚ) p.1) F *
                    (PowerSeries.coeff (R := ℚ) p.2) G
                    = ((r : ℚ) *
                        (hFpos p.1 (Nat.succ_le_of_lt hp1pos)).choose) *
                        (PowerSeries.coeff (R := ℚ) p.2) G :=
                      congrArg
                        (fun x : ℚ => x * (PowerSeries.coeff (R := ℚ) p.2) G)
                        hcoeff
                _ = (r : ℚ) *
                      ((hFpos p.1 (Nat.succ_le_of_lt hp1pos)).choose *
                        (PowerSeries.coeff (R := ℚ) p.2) G) := by
                      ring
      _ = (r : ℚ) * Finset.sum s qTerm := by
            rw [Finset.mul_sum]

end IsRMultipleIntegralPS

namespace IsRIntegralPS
private noncomputable def toZModPS {r : ℕ} {F : PowerSeries ℚ} (hF : IsRIntegralPS r F) :
    PowerSeries (ZMod r) :=
  PowerSeries.mk fun n =>
    IsRIntegralRat.toZMod ((PowerSeries.coeff (R := ℚ) n) F) (hF n)

@[simp]
private theorem coeff_toZModPS {r : ℕ} {F : PowerSeries ℚ} (hF : IsRIntegralPS r F)
    (n : ℕ) :
    (PowerSeries.coeff (R := ZMod r) n) hF.toZModPS =
      IsRIntegralRat.toZMod ((PowerSeries.coeff (R := ℚ) n) F) (hF n) := by
  simp [toZModPS]
end IsRIntegralPS
end D5.S1.Recurrence.Algebraic.DoldExponentialIntegrality

namespace D5.S1.Recurrence.Algebraic.DoldExponentialIntegrality

namespace IsRIntegralPS

private theorem toZModPS_congr_proof {r : ℕ} {F : PowerSeries ℚ}
    (hF hF' : IsRIntegralPS r F) : hF.toZModPS = hF'.toZModPS := by
  exact PowerSeries.ext (congrFun rfl)

private theorem toZModPS_eq_of_eq {r : ℕ} {F G : PowerSeries ℚ}
    (hF : IsRIntegralPS r F) (hG : IsRIntegralPS r G) (h : F = G) :
    hF.toZModPS = hG.toZModPS := by
  subst h
  exact toZModPS_congr_proof hF hG

@[simp]
private theorem toZModPS_one (r : ℕ) :
    (IsRIntegralPS.one r).toZModPS = (1 : PowerSeries (ZMod r)) := by
  ext n
  rcases eq_or_ne n 0 with hn | hn <;> simp [toZModPS, hn]

private theorem toZModPS_sub {r : ℕ} {F G : PowerSeries ℚ}
    (hF : IsRIntegralPS r F) (hG : IsRIntegralPS r G) :
    (hF.sub hG).toZModPS = hF.toZModPS - hG.toZModPS := by
  ext n
  simpa [toZModPS, map_sub] using IsRIntegralRat.toZMod_sub (hF n) (hG n)

private theorem toZModPS_mul {r : ℕ} {F G : PowerSeries ℚ}
    (hF : IsRIntegralPS r F) (hG : IsRIntegralPS r G) :
    (hF.mul hG).toZModPS = hF.toZModPS * hG.toZModPS := by
  classical
  ext n
  let f : ℕ × ℕ → ℚ := fun p =>
    ((PowerSeries.coeff (R := ℚ) p.1) F) *
      ((PowerSeries.coeff (R := ℚ) p.2) G)
  let s : Finset (ℕ × ℕ) := Finset.antidiagonal n
  have hsum : IsRIntegralRat r (Finset.sum s f) := by
    simpa [s, f, PowerSeries.coeff_mul] using (hF.mul hG n)
  calc
    (PowerSeries.coeff (R := ZMod r) n) (hF.mul hG).toZModPS
        = IsRIntegralRat.toZMod (Finset.sum s f) hsum := by
          simp [toZModPS, IsRIntegralRat.toZMod, s, f, PowerSeries.coeff_mul]
    _ = Finset.sum s (fun p => ((f p).num : ZMod r) * ((f p).den : ZMod r)⁻¹) :=
          IsRIntegralRat.toZMod_finset_sum s f
            (fun p _ => (hF p.1).mul_coprime (hG p.2)) hsum
    _ = Finset.sum s (fun p =>
          IsRIntegralRat.toZMod ((PowerSeries.coeff (R := ℚ) p.1) F) (hF p.1) *
            IsRIntegralRat.toZMod ((PowerSeries.coeff (R := ℚ) p.2) G) (hG p.2)) := by
          apply Finset.sum_congr rfl
          intro p _
          simpa [f, IsRIntegralRat.toZMod] using
            IsRIntegralRat.toZMod_mul (hF p.1) (hG p.2)
    _ = (PowerSeries.coeff (R := ZMod r) n) (hF.toZModPS * hG.toZModPS) := by
          simp [s, toZModPS, PowerSeries.coeff_mul]

private theorem toZModPS_pow {r : ℕ} {F : PowerSeries ℚ} (hF : IsRIntegralPS r F)
    (k : ℕ) :
    (hF.pow k).toZModPS = hF.toZModPS ^ k := by
  induction k with
  | zero =>
      calc
        (hF.pow 0).toZModPS = (IsRIntegralPS.one r).toZModPS :=
          toZModPS_congr_proof _ _
        _ = 1 := toZModPS_one r
        _ = hF.toZModPS ^ 0 := by simp
  | succ k ih =>
      have hmul : IsRIntegralPS r (F ^ k * F) := (hF.pow k).mul hF
      calc
        (hF.pow (k + 1)).toZModPS
            = hmul.toZModPS :=
              toZModPS_eq_of_eq _ _ (by rw [pow_succ])
        _ = (hF.pow k).toZModPS * hF.toZModPS := toZModPS_mul (hF.pow k) hF
        _ = hF.toZModPS ^ (k + 1) := by rw [ih, pow_succ]

private theorem toZModPS_subst_X_pow {r k : ℕ} (hk : k ≠ 0) {F : PowerSeries ℚ}
    (hF : IsRIntegralPS r F) :
    (hF.subst_X_pow hk).toZModPS =
      PowerSeries.subst (PowerSeries.X ^ k) hF.toZModPS := by
  ext n
  rcases em (k ∣ n) with hkn | hkn <;>
    simp [toZModPS, PowerSeries.coeff_subst_X_pow, hk, hkn, IsRIntegralRat.toZMod]

private theorem pow_r_sub_subst_X_pow_r_in_r_smul
    (r : ℕ) [Fact (Nat.Prime r)] {F : PowerSeries ℚ}
    (hF : IsRIntegralPS r F) (n : ℕ) :
    ∃ q : ℚ, IsRIntegralRat r q ∧
      (PowerSeries.coeff (R := ℚ) n)
        (F ^ r - PowerSeries.subst (PowerSeries.X ^ r) F) = (r : ℚ) * q := by
  let hr : r ≠ 0 := (Fact.out : Nat.Prime r).ne_zero
  let hSub : IsRIntegralPS r (PowerSeries.subst (PowerSeries.X ^ r) F) :=
    hF.subst_X_pow hr
  let hDiff : IsRIntegralPS r (F ^ r - PowerSeries.subst (PowerSeries.X ^ r) F) :=
    (hF.pow r).sub hSub
  have hfresh :
      PowerSeries.subst (PowerSeries.X ^ r) hF.toZModPS = hF.toZModPS ^ r := by
    rw [← PowerSeries.expand_apply (p := r) (hp := hr)]
    exact powerSeries_expand_zmod hF.toZModPS
  have hred : hDiff.toZModPS = 0 := by
    calc
      hDiff.toZModPS
          = (hF.pow r).toZModPS - hSub.toZModPS := toZModPS_sub (hF.pow r) hSub
      _ = hF.toZModPS ^ r -
            PowerSeries.subst (PowerSeries.X ^ r) hF.toZModPS := by
              rw [toZModPS_pow hF r, toZModPS_subst_X_pow hr hF]
      _ = 0 := by rw [hfresh, sub_self]
  have hz :
      IsRIntegralRat.toZMod
        ((PowerSeries.coeff (R := ℚ) n)
          (F ^ r - PowerSeries.subst (PowerSeries.X ^ r) F))
        (hDiff n) = 0 := by
    have hc := congrArg ((PowerSeries.coeff (R := ZMod r) n)) hred
    simpa [hDiff] using hc
  exact IsRIntegralRat.exists_eq_natCast_mul_of_toZMod_eq_zero (hDiff n) hz

private theorem coeff_pow_eq_trunc_add
    {F : PowerSeries ℚ} {n k : ℕ} (hn : 0 < n)
    (hF0 : PowerSeries.constantCoeff F = 1) :
    (PowerSeries.coeff (R := ℚ) n) (F ^ k) =
      (PowerSeries.coeff (R := ℚ) n)
        (((PowerSeries.trunc n F : Polynomial ℚ) : PowerSeries ℚ) ^ k) +
        (k : ℚ) * (PowerSeries.coeff (R := ℚ) n) F := by
  let A : PowerSeries ℚ := ((PowerSeries.trunc n F : Polynomial ℚ) : PowerSeries ℚ)
  have hA0 : PowerSeries.constantCoeff A = 1 := by
    simp [A, PowerSeries.coeff_trunc, hn, hF0]
  have hc : PowerSeries.coeff n (F ^ k) - PowerSeries.coeff n (A ^ k) =
      (k : ℚ) * (PowerSeries.coeff n F - PowerSeries.coeff n A) := by
    apply D5.S1.Recurrence.LinearRows.LinearExponentDyadicSupport.pow_change hF0 hA0
    intro j hj
    simp [A, PowerSeries.coeff_trunc, hj]
  have hAn : PowerSeries.coeff n A = 0 := by simp [A, PowerSeries.coeff_trunc]
  rw [hAn, sub_zero] at hc
  change PowerSeries.coeff n (F ^ k) = PowerSeries.coeff n (A ^ k) + _
  linear_combination hc

private theorem dieudonneDwork_mpr
    (r : ℕ) [Fact (Nat.Prime r)] {F : PowerSeries ℚ}
    (hF1 : PowerSeries.constantCoeff F = 1)
    (hQuotient : ∀ n : ℕ, 1 ≤ n →
      ∃ q : ℚ, IsRIntegralRat r q ∧
        (PowerSeries.coeff (R := ℚ) n)
          (F ^ r * (PowerSeries.subst (PowerSeries.X ^ r) F)⁻¹ - 1) =
            (r : ℚ) * q) :
    IsRIntegralPS r F := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn0 : n = 0
      · simpa [hn0, PowerSeries.coeff_zero_eq_constantCoeff, hF1] using
          IsRIntegralRat.one_coprime r
      · have hn : 0 < n := Nat.pos_of_ne_zero hn0
        let hr : r ≠ 0 := (Fact.out : Nat.Prime r).ne_zero
        let SF : PowerSeries ℚ := PowerSeries.subst (PowerSeries.X ^ r) F
        let Q : PowerSeries ℚ := F ^ r * SF⁻¹ - 1
        have hS0 : PowerSeries.constantCoeff SF = 1 := by
          show PowerSeries.constantCoeff (PowerSeries.subst (PowerSeries.X ^ r) F) = 1
          rw [PowerSeries.constantCoeff_subst_X_pow hr, hF1, map_one]
        have hQ0 : (PowerSeries.coeff (R := ℚ) 0) Q = 0 := by
          simp [Q, SF, hF1, hS0]
        have hQpos :
            ∀ i : ℕ, 1 ≤ i →
              ∃ q : ℚ, IsRIntegralRat r q ∧
                (PowerSeries.coeff (R := ℚ) i) Q = (r : ℚ) * q := by
          intro i hi
          simpa [Q, SF] using hQuotient i hi
        have hS_lower :
            ∀ j : ℕ, j < n →
              IsRIntegralRat r ((PowerSeries.coeff (R := ℚ) j) SF) := by
          intro j hj
          change IsRIntegralRat r
            ((PowerSeries.coeff (R := ℚ) j)
              (PowerSeries.subst (PowerSeries.X ^ r) F))
          rw [PowerSeries.coeff_subst_X_pow (R := ℚ) (S := ℚ) hr F j]
          by_cases hdiv : r ∣ j
          · have hjdiv : j / r < n :=
              lt_of_le_of_lt (Nat.div_le_self j r) hj
            simpa [hdiv] using ih (j / r) hjdiv
          · simp [hdiv, IsRIntegralRat.zero]
        have hQS : Q * SF = F ^ r - SF := by
          calc
            Q * SF = (F ^ r * SF⁻¹ - 1) * SF := rfl
            _ = F ^ r * (SF⁻¹ * SF) - SF := by ring
            _ = F ^ r - SF := by
              rw [PowerSeries.inv_mul_cancel SF (by simp [hS0])]
              ring
        rcases IsRMultipleIntegralPS.coeff_mul_left_multiple_pos_right_integral_lt
            hQ0 hQpos hS_lower with ⟨qD, hqD, hqDcoeffQS⟩
        have hqDcoeff :
            (PowerSeries.coeff (R := ℚ) n) (F ^ r - SF) = (r : ℚ) * qD := by
          simpa [hQS] using hqDcoeffQS
        let A : PowerSeries ℚ := ((PowerSeries.trunc n F : Polynomial ℚ) : PowerSeries ℚ)
        have hA_integral : IsRIntegralPS r A := by
          intro m
          by_cases hm : m < n
          · simpa [A, PowerSeries.coeff_trunc, hm] using ih m hm
          · simp [A, PowerSeries.coeff_trunc, hm, IsRIntegralRat.zero]
        have hSubstA :
            (PowerSeries.coeff (R := ℚ) n) SF =
              (PowerSeries.coeff (R := ℚ) n)
                (PowerSeries.subst (PowerSeries.X ^ r) A) := by
          change
            (PowerSeries.coeff (R := ℚ) n)
                (PowerSeries.subst (PowerSeries.X ^ r) F) =
              (PowerSeries.coeff (R := ℚ) n)
                (PowerSeries.subst (PowerSeries.X ^ r) A)
          rw [PowerSeries.coeff_subst_X_pow (R := ℚ) (S := ℚ) hr F n,
            PowerSeries.coeff_subst_X_pow (R := ℚ) (S := ℚ) hr A n]
          by_cases hdiv : r ∣ n
          · have hdivlt : n / r < n :=
              Nat.div_lt_self hn (Fact.out : Nat.Prime r).one_lt
            simp [hdiv, A, PowerSeries.coeff_trunc, hdivlt]
          · simp [hdiv]
        have hPow :
            (PowerSeries.coeff (R := ℚ) n) (F ^ r) =
              (PowerSeries.coeff (R := ℚ) n) (A ^ r) +
                (r : ℚ) * (PowerSeries.coeff (R := ℚ) n) F := by
          simpa [A] using coeff_pow_eq_trunc_add (F := F) (n := n) (k := r) hn hF1
        have hDiff :
            (PowerSeries.coeff (R := ℚ) n) (F ^ r - SF) =
              (PowerSeries.coeff (R := ℚ) n)
                (A ^ r - PowerSeries.subst (PowerSeries.X ^ r) A) +
                (r : ℚ) * (PowerSeries.coeff (R := ℚ) n) F := by
          rw [map_sub, map_sub, hPow, hSubstA]
          ring
        rcases pow_r_sub_subst_X_pow_r_in_r_smul r hA_integral n with
          ⟨qA, hqA, hqAcoeff⟩
        have hmain :
            (r : ℚ) * (PowerSeries.coeff (R := ℚ) n) F =
              (r : ℚ) * (qD - qA) := by
          calc
            (r : ℚ) * (PowerSeries.coeff (R := ℚ) n) F
                =
                  (PowerSeries.coeff (R := ℚ) n) (F ^ r - SF) -
                    (PowerSeries.coeff (R := ℚ) n)
                      (A ^ r - PowerSeries.subst (PowerSeries.X ^ r) A) := by
                    rw [hDiff]
                    ring
            _ = (r : ℚ) * qD - (r : ℚ) * qA := by
                  rw [hqDcoeff, hqAcoeff]
            _ = (r : ℚ) * (qD - qA) := by ring
        have hrQ : (r : ℚ) ≠ 0 := by
          exact_mod_cast (Fact.out : Nat.Prime r).ne_zero
        have hcoeff :
            (PowerSeries.coeff (R := ℚ) n) F = qD - qA :=
          mul_left_cancel₀ hrQ hmain
        rw [hcoeff]
        exact hqD.sub hqA
end IsRIntegralPS

end D5.S1.Recurrence.Algebraic.DoldExponentialIntegrality

namespace D5.S1.Recurrence.Algebraic.DoldExponentialIntegrality
open PowerSeries Finset

theorem localRat_iff_val_nonneg (p : ℕ) (hp : p.Prime) (q : ℚ) :
    IsRIntegralRat p q ↔ 0 ≤ padicValRat p q := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hd0 : q.den ≠ 0 := q.den_nz
  have he : IsRIntegralRat p q ↔ padicValNat p q.den = 0 := by
    rw [IsRIntegralRat, Nat.coprime_comm, hp.coprime_iff_not_dvd, padicValNat.eq_zero_iff]
    simp [hp.ne_one, hd0]
  rw [he, padicValRat_def]
  constructor
  · intro h
    simp [h]
  · intro h
    by_contra hd
    have hdvd := (dvd_iff_padicValNat_ne_zero q.den_nz).mpr hd
    have hc : q.num.natAbs.Coprime p := Nat.Coprime.coprime_dvd_right hdvd q.reduced
    have hnum := padicValNat.eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hc.symm)
    change 0 ≤ (padicValNat p q.num.natAbs : ℤ) - (padicValNat p q.den : ℤ) at h
    rw [hnum] at h
    omega

theorem expSeries_coeff (h : PowerSeries ℚ) (hh : constantCoeff h = 0) (n : ℕ) :
    coeff n ((PowerSeries.subst h (exp ℚ))) =
      ∑ j ∈ range (n + 1), coeff n (h ^ j) / (j.factorial : ℚ) := by
  classical
  rw [coeff_subst' (.of_constantCoeff_zero hh)]
  simp only [coeff_exp, smul_eq_mul]
  rw [finsum_eq_sum_of_support_subset]
  · apply sum_congr rfl
    intro j hj
    simp
    ring
  · intro j hj
    by_contra hjn
    have hlt : n < j := by simp only [mem_coe, mem_range] at hjn; omega
    have hz : coeff n (h ^ j) = 0 :=
      X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hh) j) n hlt
    exact hj (by simp [hz])

theorem expSeries_constant {h : PowerSeries ℚ} (hh : constantCoeff h = 0) :
    constantCoeff ((PowerSeries.subst h (exp ℚ))) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, expSeries_coeff _ hh]
  simp

theorem expSeries_derivative {h : PowerSeries ℚ} (hh : constantCoeff h = 0) :
    PowerSeries.derivative (R := ℚ) ((PowerSeries.subst h (exp ℚ))) = (PowerSeries.subst h (exp ℚ)) * PowerSeries.derivative (R := ℚ) h := by
  rw [derivative_subst (.of_constantCoeff_zero hh), derivative_exp]


private theorem first_order_unique {f g a : PowerSeries ℚ}
    (hf0 : constantCoeff f = 1) (hg0 : constantCoeff g = 1)
    (hf : PowerSeries.derivative (R := ℚ) f = f * a) (hg : PowerSeries.derivative (R := ℚ) g = g * a) : f = g := by
  apply D5.S1.Recurrence.Residue.ParametricExponentialSquareCongruence.linear_ode_unique f g a
  · simp [coeff_zero_eq_constantCoeff, hf0, hg0]
  · simpa [mul_comm] using hf
  · simpa [mul_comm] using hg

theorem expSeries_add {f g : PowerSeries ℚ}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    (PowerSeries.subst (f + g) (exp ℚ)) = (PowerSeries.subst f (exp ℚ)) * (PowerSeries.subst g (exp ℚ)) := by
  apply first_order_unique (a := PowerSeries.derivative (R := ℚ) f + PowerSeries.derivative (R := ℚ) g)
  · apply expSeries_constant
    simp [hf, hg]
  · simp [expSeries_constant hf, expSeries_constant hg]
  · rw [expSeries_derivative (by simp [hf, hg]), map_add]
  · rw [Derivation.leibniz, expSeries_derivative hf, expSeries_derivative hg]
    simp only [smul_eq_mul]
    ring

theorem expSeries_nsmul {f : PowerSeries ℚ} (hf : constantCoeff f = 0) (n : ℕ) :
    (PowerSeries.subst (n • f) (exp ℚ)) = (PowerSeries.subst f (exp ℚ)) ^ n := by
  let hs : HasSubst f := .of_constantCoeff_zero hf
  rw [← subst_pow hs, exp_pow_eq_rescale_exp, rescale_eq_subst,
    subst_comp_subst_apply (HasSubst.smul_X' (n : ℚ)) hs,
    subst_smul hs, subst_X hs, Nat.cast_smul_eq_nsmul]

private theorem expSeries_neg {f : PowerSeries ℚ} (hf : constantCoeff f = 0) :
    (PowerSeries.subst (-f) (exp ℚ)) = ((PowerSeries.subst f (exp ℚ)))⁻¹ := by
  apply (eq_inv_iff_mul_eq_one (by rw [expSeries_constant hf]; norm_num)).mpr
  rw [← expSeries_add (by simp [hf]) hf, neg_add_cancel]
  simp [subst_zero_eq_C_constantCoeff]

private theorem expSeries_subst (h : PowerSeries ℚ) (hh : constantCoeff h = 0)
    (p : ℕ) (hp : p ≠ 0) :
    (PowerSeries.subst (h.subst ((X : PowerSeries ℚ) ^ p)) (exp ℚ)) = PowerSeries.subst ((X : PowerSeries ℚ) ^ p) (PowerSeries.subst h (exp ℚ)) := by
  exact (subst_comp_subst_apply (.of_constantCoeff_zero hh) (.X_pow hp) _).symm

private theorem exp_multiple (p : ℕ) (hp : p.Prime) (g : PowerSeries ℚ)
    (hg : constantCoeff g = 0) (hl : IsRIntegralPS p g) :
    IsRMultipleIntegralPS p ((PowerSeries.subst (C (p : ℚ) * g) (exp ℚ)) - 1) := by
  let : Fact p.Prime := ⟨hp⟩
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  intro n
  refine ⟨coeff n ((PowerSeries.subst (C (p : ℚ) * g) (exp ℚ)) - 1) / p, ?_, ?_⟩
  · by_cases hn : n = 0
    · subst n
      simp only [map_sub, coeff_zero_eq_constantCoeff,
        expSeries_constant (show constantCoeff (C (p : ℚ) * g) = 0 by simp [hg]),
        map_one, sub_self, zero_div]
      exact IsRIntegralRat.zero p
    · rw [map_sub, coeff_one, if_neg hn, sub_zero,
        expSeries_coeff _ (by simp [hg]), sum_div]
      apply IsRIntegralRat.sum
      intro j hj
      have hc : coeff n ((C (p : ℚ) * g) ^ j) / (j.factorial : ℚ) / p =
          ((p : ℚ) ^ j / (j.factorial : ℚ) / p) * coeff n (g ^ j) := by
        rw [mul_pow, ← map_pow, coeff_C_mul]
        ring
      rw [hc]
      by_cases hj0 : j = 0
      · subst j
        simp only [pow_zero, coeff_one, if_neg hn, mul_zero]
        exact IsRIntegralRat.zero p
      · refine IsRIntegralRat.mul_coprime ?_ (hl.pow j n)
        apply (localRat_iff_val_nonneg p hp _).mpr
        rw [padicValRat.div (div_ne_zero (pow_ne_zero _ hpQ)
          (by exact_mod_cast Nat.factorial_ne_zero j)) hpQ,
          padicValRat.div (pow_ne_zero _ hpQ) (by exact_mod_cast Nat.factorial_ne_zero j),
          padicValRat.pow, padicValRat.self hp.one_lt, mul_one, padicValRat.of_nat]
        have hj := padicValNat_factorial_lt_of_ne_zero p hj0
        omega
  · field_simp

theorem local_exp_of_log_difference (p : ℕ) (hp : p.Prime)
    (h : PowerSeries ℚ) (hh : constantCoeff h = 0)
    (hl : IsRIntegralPS p (h - C ((p : ℚ)⁻¹) * h.subst ((X : PowerSeries ℚ) ^ p))) :
    IsRIntegralPS p ((PowerSeries.subst h (exp ℚ))) := by
  let : Fact p.Prime := ⟨hp⟩
  let g := h - C ((p : ℚ)⁻¹) * h.subst ((X : PowerSeries ℚ) ^ p)
  have hg : constantCoeff g = 0 := by
    dsimp [g]
    rw [map_sub, map_mul, constantCoeff_C, constantCoeff_subst_X_pow hp.ne_zero, hh]
    simp
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hs0 : constantCoeff (h.subst ((X : PowerSeries ℚ) ^ p)) = 0 := by
    rw [constantCoeff_subst_X_pow hp.ne_zero, hh, map_zero]
  have he : C (p : ℚ) * g = p • h + -(h.subst ((X : PowerSeries ℚ) ^ p)) := by
    dsimp [g]
    rw [mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hpQ, map_one, one_mul,
      map_natCast, nsmul_eq_mul, sub_eq_add_neg]
  have hexp : (PowerSeries.subst (C (p : ℚ) * g) (exp ℚ)) =
      ((PowerSeries.subst h (exp ℚ))) ^ p * (PowerSeries.subst ((X : PowerSeries ℚ) ^ p) (PowerSeries.subst h (exp ℚ)))⁻¹ := by
    rw [he, expSeries_add (by simp [hh]) (by simp [hs0]),
      expSeries_nsmul hh, expSeries_neg hs0,
      expSeries_subst h hh p hp.ne_zero]
  apply IsRIntegralPS.dieudonneDwork_mpr p (expSeries_constant hh)
  intro n hn
  have hm := exp_multiple p hp g hg hl n
  rw [hexp] at hm
  exact hm

end D5.S1.Recurrence.Algebraic.DoldExponentialIntegrality
end

/- The local exponential criterion below is Dieudonné–Dwork. The application
to Hanna's series is also documented by Lien-Hung Su (Theorem 3.2)
and the-omega-institute/trureturing (HannaQuadraticExponentialDyadicDenominator).
Here Euler's theorem modulo prime powers gives the ghost congruence. -/
namespace QuadraticExponential
open PowerSeries
open OMA.S_oeis_a174491 (logSeries expSeries)

private theorem ghost_congruence {p b : ℕ} (hp : p.Prime) (hb : b.Coprime p) (m : ℕ) :
    b^((p*m)^2) ≡ b^(m^2) [MOD p^(padicValNat p m+1)] := by
  let a := padicValNat p m
  let M := p^(a+1)
  have hcop : b.Coprime M := hb.pow_right _
  have hEuler := Nat.ModEq.pow_totient hcop
  obtain ⟨k,hk⟩ : p^a ∣ m := pow_padicValNat_dvd
  have he : (p*m)^2 = m^2 + M.totient*((p+1)*k*m) := by
    rw [show M.totient = p^a*(p-1) from Nat.totient_prime_pow_succ hp a]
    have ep : ∃ u, p = u+1 := ⟨p-1,by have := hp.pos; omega⟩
    obtain ⟨u,hu⟩ := ep
    rw [hk,hu]
    simp only [Nat.add_sub_cancel]
    ring
  rw [he, pow_add b (m^2), pow_mul b M.totient]
  simpa using (hEuler.pow ((p+1)*k*m)).mul_left (b^(m^2))

private theorem fraction_coprime {p d : ℕ} (hd : d.Coprime p) (z : ℤ) :
    ((z : ℚ) / (d : ℚ)).den.Coprime p := by
  apply Nat.Coprime.of_dvd_left _ hd
  have h := Rat.den_dvd z (d : ℤ)
  rw [Rat.divInt_eq_div, Int.cast_natCast] at h
  exact_mod_cast h

private theorem cancel_fraction {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) {z : ℤ}
    (h : (p : ℤ) ^ padicValNat p d ∣ z) :
    ((z : ℚ) / (d : ℚ)).den.Coprime p := by
  obtain ⟨w, hw⟩ := h
  let q := d.divMaxPow p
  have hq : q.Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_divMaxPow hp.one_lt hd)).symm
  have he : (p : ℚ) ^ padicValNat p d * (q : ℚ) = (d : ℚ) := by
    exact_mod_cast Nat.pow_padicValNat_mul_divMaxPow p d
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hf : (z : ℚ) / (d : ℚ) = (w : ℚ) / (q : ℚ) := by
    rw [hw, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← he]
    exact mul_div_mul_left _ _ (pow_ne_zero _ hpQ)
  rw [hf]
  exact fraction_coprime hq w

private theorem local_nondiv {p n : ℕ} (hp : p.Prime) (h2 : (2 : ℕ).Coprime p) (hpn : ¬ p ∣ n) :
    (coeff n logSeries).den.Coprime p := by
  have hn : n ≠ 0 := fun h => hpn (h ▸ dvd_zero _)
  have h := fraction_coprime ((hp.coprime_iff_not_dvd.mpr hpn).symm.mul_left (h2.pow_left (n^2))) 1
  simpa [logSeries, hn] using h

private theorem local_div {p k : ℕ} (hp : p.Prime) (h2 : (2 : ℕ).Coprime p) (hk : k ≠ 0) :
    (coeff (p*k) logSeries - (p : ℚ)⁻¹ * coeff k logSeries).den.Coprime p := by
  let : Fact p.Prime := ⟨hp⟩
  let d := (p*k)*2^((p*k)^2+k^2)
  let z := (2 : ℤ)^(k^2) - (2 : ℤ)^((p*k)^2)
  have hpk : p*k ≠ 0 := mul_ne_zero hp.ne_zero hk
  have hd : d ≠ 0 := mul_ne_zero hpk (by positivity)
  have hval : padicValNat p d = padicValNat p k + 1 := by
    dsimp only [d]
    rw [padicValNat.mul hpk (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)), padicValNat.mul hp.ne_zero hk,
      padicValNat.pow, padicValNat.eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp h2.symm),
      padicValNat.self hp.one_lt]
    omega
  have hz : (p : ℤ)^padicValNat p d ∣ z := by
    rw [hval]
    simpa only [Nat.cast_pow, Nat.cast_ofNat, z] using (ghost_congruence hp h2 k).dvd
  have hq : coeff (p*k) logSeries - (p : ℚ)⁻¹ * coeff k logSeries = (z : ℚ)/(d : ℚ) := by
    simp only [logSeries, coeff_mk, if_neg hpk, if_neg hk, z, d, Int.cast_sub, Int.cast_pow,
      Int.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    field_simp
  rw [hq]
  exact cancel_fraction hp hd hz

theorem log_difference_integral {p : ℕ} (hp : p.Prime) (hodd : Odd p) (n : ℕ) :
    (coeff n (logSeries - C ((p : ℚ)⁻¹) * logSeries.subst ((X : PowerSeries ℚ)^p))).den.Coprime p := by
  rw [map_sub, coeff_C_mul, coeff_subst_X_pow hp.ne_zero]
  simp only [Algebra.algebraMap_self_apply]
  by_cases hn : n = 0
  · subst n
    simp [logSeries]
  by_cases hd : p ∣ n
  · rw [if_pos hd]
    have hk := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hp.pos
    simpa only [Nat.mul_div_cancel' hd] using local_div hp hodd.coprime_two_right.symm hk.ne'
  · rw [if_neg hd, mul_zero, sub_zero]
    exact local_nondiv hp hodd.coprime_two_right.symm hd

end QuadraticExponential

namespace QuadraticExponential
open PowerSeries
open OMA.S_oeis_a174491 (logSeries expSeries)
open D5.S1.Recurrence.Algebraic.DoldExponentialIntegrality (local_exp_of_log_difference)

/-- The exponential has no odd prime in the reduced denominator of any coefficient. -/
theorem odd_prime_coprime {p : ℕ} (hp : p.Prime) (hodd : Odd p) (n : ℕ) :
    (coeff n expSeries).den.Coprime p := by
  have h0 : constantCoeff logSeries = 0 := by
    simp [logSeries]
  exact local_exp_of_log_difference p hp logSeries h0
    (log_difference_integral hp hodd) n

end QuadraticExponential

namespace ExponentialDyadicValuation

open Finset

def Recurrence (c : ℕ → ℚ) : Prop :=
  ∀ n : ℕ, 0<n → (n:ℚ)*c n = ∑ j ∈ range n, c j * ((2:ℚ)^((n-j)^2))⁻¹

theorem coeff_pos {c : ℕ → ℚ} (h0 : c 0=1) (hrec : Recurrence c) (n : ℕ) : 0 < c n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · simp [hn,h0]
    have hn' := Nat.pos_of_ne_zero hn
    have hh : 0 < ∑ j ∈ range n, c j * ((2:ℚ)^((n-j)^2))⁻¹ :=
      sum_pos (fun j hj => mul_pos (ih _ (mem_range.mp hj)) (by positivity)) ⟨0,mem_range.mpr hn'⟩
    rw [← hrec n hn'] at hh
    exact pos_of_mul_pos_right hh (Nat.cast_nonneg n)

private theorem unique_min {n : ℕ} (hn : 0<n) (f : ℕ → ℚ) (hpos : ∀ i, 0<f i)
    (hmin : ∀ j, 0<j → j<n → padicValRat 2 (f 0)<padicValRat 2 (f j)) :
    padicValRat 2 (∑ j ∈ range n, f j) = padicValRat 2 (f 0) := by
  let S := (range n).erase 0
  rw [← Finset.add_sum_erase (range n) f (mem_range.mpr hn)]
  change padicValRat 2 (f 0 + ∑ i ∈ S, f i) = _
  by_cases hS : S.Nonempty
  · have hsum : 0 < ∑ i ∈ S, f i := sum_pos (fun i _ => hpos i) hS
    apply padicValRat.add_eq_of_lt (add_pos (hpos 0) hsum).ne' (hpos _).ne' hsum.ne'
    apply padicValRat.lt_sum_of_lt hS _ hpos
    intro i hi
    obtain ⟨hi₀,hin⟩ := mem_erase.mp hi
    exact hmin i (Nat.pos_of_ne_zero hi₀) (mem_range.mp hin)
  · rw [not_nonempty_iff_eq_empty.mp hS]
    simp

private theorem inv_pow_val (j : ℕ) :
    padicValRat 2 (((2:ℚ)^(j^2))⁻¹) = -(j:ℤ)^2 := by
  calc
    _ = -((j^2:ℕ):ℤ) := padicValRat.self_pow_inv (p := 2) _
    _ = _ := by norm_cast

/-- The m=n summand is the unique least-valued term of the differentiated recurrence. -/
theorem coefficient_valuation {c : ℕ → ℚ} (h0 : c 0 = 1) (hrec : Recurrence c) (n : ℕ) :
    padicValRat 2 (c n) = -(n:ℤ)^2 - (padicValNat 2 n : ℤ) := by
  have hpos := coeff_pos h0 hrec
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · simp [hn,h0]
    have hn' := Nat.pos_of_ne_zero hn
    let f (j : ℕ) := c j * ((2:ℚ)^((n-j)^2))⁻¹
    have hf (j) : 0<f j := mul_pos (hpos _) (by positivity)
    have hf0 : padicValRat 2 (f 0) = -(n:ℤ)^2 := by
      simp only [f,h0,Nat.sub_zero,one_mul]
      exact inv_pow_val n
    have hsmall (j : ℕ) (hj : 0<j) (hjn : j<n) : padicValRat 2 (f 0) < padicValRat 2 (f j) := by
      have hval : padicValNat 2 j < j :=
        (padicValNat_le_nat_log j).trans_lt (Nat.log_lt_self 2 hj.ne')
      rw [hf0]
      change _ < padicValRat 2 (c j * ((2:ℚ)^((n-j)^2))⁻¹)
      rw [padicValRat.mul (hpos _).ne' (by positivity), ih j hjn,inv_pow_val]
      rw [Nat.cast_sub hjn.le]
      have hjz : (0:ℤ)<j := by exact_mod_cast hj
      have hdiff : (1:ℤ) ≤ (n:ℤ)-j := by omega
      have hvalz : (padicValNat 2 j : ℤ)<j := by exact_mod_cast hval
      nlinarith [mul_nonneg (sub_nonneg.mpr hdiff) hjz.le]
    have hsum := unique_min hn' f hf hsmall
    change padicValRat 2 (∑ j ∈ range n, c j * ((2:ℚ)^((n-j)^2))⁻¹) = _ at hsum
    rw [← hrec n hn', padicValRat.mul (by exact_mod_cast hn) (hpos _).ne', padicValRat.of_nat, hf0] at hsum
    omega

/-- Exact exponent of 2 in the reduced denominator. -/
theorem denominator_valuation {c : ℕ → ℚ} (h0 : c 0 = 1) (hrec : Recurrence c) (n : ℕ) :
    padicValNat 2 (c n).den = n^2 + padicValNat 2 n := by
  by_cases hn : n=0
  · simp [hn,h0]
  have hv := coefficient_valuation h0 hrec n
  change (padicValNat 2 (c n).num.natAbs : ℤ) - (padicValNat 2 (c n).den : ℤ) =
    -(n:ℤ)^2 - (padicValNat 2 n : ℤ) at hv
  have hs : 0 < (n:ℤ)^2 := by positivity
  have hden : padicValNat 2 (c n).den ≠ 0 := by omega
  have hd : 2 ∣ (c n).den := (dvd_iff_padicValNat_ne_zero (c n).den_pos.ne').mpr hden
  have hcop : (c n).num.natAbs.Coprime 2 := Nat.Coprime.coprime_dvd_right hd (c n).reduced
  have hnum := padicValNat.eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hcop.symm)
  rw [hnum] at hv
  have hz : (padicValNat 2 (c n).den : ℤ) = (n:ℤ)^2 + (padicValNat 2 n : ℤ) := by omega
  exact_mod_cast hz

theorem exact_power_divides_denominator {c : ℕ → ℚ} (h0 : c 0 = 1) (hrec : Recurrence c) (n : ℕ) :
    2^(n^2+padicValNat 2 n) ∣ (c n).den ∧ ¬2^(n^2+padicValNat 2 n + 1) ∣ (c n).den := by
  rw [← denominator_valuation h0 hrec n]
  exact ⟨pow_padicValNat_dvd, pow_succ_padicValNat_not_dvd (c n).den_pos.ne'⟩


end ExponentialDyadicValuation

namespace OMA.S_oeis_a174491
open PowerSeries




theorem logSeries_constant : constantCoeff logSeries = 0 := by
  rw [← coeff_zero_eq_constantCoeff, logSeries, coeff_mk]
  simp

theorem expSeries_zero : coeff 0 expSeries = 1 := by
  have h := HasSubst.of_constantCoeff_zero' logSeries_constant
  rw [expSeries, coeff_subst' h, finsum_eq_single _ 0]
  · simp
  · intro k hk
    simp [coeff_zero_eq_constantCoeff, logSeries_constant, hk]

theorem expSeries_derivative :
    derivative ℚ expSeries = expSeries * derivative ℚ logSeries := by
  rw [expSeries, derivative_subst (.of_constantCoeff_zero' logSeries_constant), derivative_exp]

theorem logSeries_derivative_coeff (m : ℕ) :
    coeff m (derivative ℚ logSeries) = ((2:ℚ)^((m+1)^2))⁻¹ := by
  rw [coeff_derivative, logSeries, coeff_mk, if_neg (Nat.succ_ne_zero m), Nat.cast_add_one]
  field_simp

theorem expSeries_recurrence (n : ℕ) (hn : 0 < n) :
    (n:ℚ) * coeff n expSeries =
      ∑ j ∈ Finset.range n, coeff j expSeries * ((2:ℚ)^((n-j)^2))⁻¹ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := congrArg (coeff k) expSeries_derivative
  rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i expSeries * coeff j (derivative ℚ logSeries))] at h
  rw [Nat.cast_succ, mul_comm, h]
  apply Finset.sum_congr rfl
  intro j hj
  rw [logSeries_derivative_coeff]
  have hjk := Finset.mem_range_succ_iff.mp hj
  rw [show k.succ - j = k - j + 1 by omega]

end OMA.S_oeis_a174491

open PowerSeries
namespace OMA.S_oeis_a174491

theorem source_recurrence :
    ExponentialDyadicValuation.Recurrence (fun n => coeff n expSeries) :=
  expSeries_recurrence

theorem source_denominator_valuation (n : ℕ) :
    padicValNat 2 (coeff n expSeries).den = n^2 + padicValNat 2 n :=
  ExponentialDyadicValuation.denominator_valuation
    (c := fun n => coeff n expSeries) expSeries_zero source_recurrence n

theorem source_two_part (n : ℕ) :
    2^(n^2+padicValNat 2 n) ∣ (coeff n expSeries).den ∧
    ¬ 2^(n^2+padicValNat 2 n+1) ∣ (coeff n expSeries).den :=
  ExponentialDyadicValuation.exact_power_divides_denominator
    (c := fun n => coeff n expSeries) expSeries_zero source_recurrence n

end OMA.S_oeis_a174491

namespace DyadicDenominator

/-- A known exact power of two determines a positive integer once every odd
prime has been excluded as a divisor. -/
theorem eq_two_pow {d e : ℕ} (hpow : 2^e ∣ d)
    (hnext : ¬ 2^(e+1) ∣ d) (hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ d) :
    d = 2^e := by
  obtain ⟨m, hm⟩ := hpow
  have hmeq : m = 1 := by
    by_contra hne
    have hp := Nat.minFac_prime hne
    have hq : m.minFac ∣ m := Nat.minFac_dvd m
    have hqd : m.minFac ∣ d := hm ▸ hq.trans (dvd_mul_left m (2^e))
    by_cases htwo : m.minFac = 2
    · rw [htwo] at hq
      exact hnext (by simpa [pow_succ, hm] using Nat.mul_dvd_mul_left (2^e) hq)
    · exact hodd _ hp htwo hqd
  simpa [hmeq] using hm

end DyadicDenominator

open OMA.S_oeis_a174491 PowerSeries in
theorem OMA.S_oeis_a174491.denominator_formula : ∀ n : ℕ, 0 < n →
    (coeff n expSeries).den = 2 ^ (n ^ 2 + padicValNat 2 n) := by
  intro n _
  obtain ⟨hpow, hnext⟩ := source_two_part n
  apply DyadicDenominator.eq_two_pow hpow hnext
  intro p hp hne
  exact hp.coprime_iff_not_dvd.mp
    (QuadraticExponential.odd_prime_coprime hp (hp.odd_of_ne_two hne) n).symm
