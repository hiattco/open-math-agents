import ShortIntervals
import DensityThresholds
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp

namespace ErdosDensityScales

open ShortIntervals
local notation "r" => Set.IsAPOfLengthFree.maxCard

-- Subadditivity, its multiple-scale consequence, and monotonicity on powers
-- of four are due to @mucoucah in the project's merged Erdős 142 reduction R3.
lemma r_add_le {k : ℕ} (hk : 1 < k) (M N : ℕ) :
    r k (M + N) ≤ r k M + r k N := by
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer hk (M + N)
  let L := S.filter (· ≤ M)
  let R := S.filter (fun x => ¬ x ≤ M)
  let U := (Finset.Icc 1 N).filter (fun x => M + x ∈ S)
  have hL : L.card ≤ r k M := by
    apply le_extremal
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hxM⟩
    · exact fun T hT hAP => hf T (hT.trans (Finset.filter_subset _ _)) hAP
  have hU : U.card ≤ r k N := by
    apply le_extremal (Finset.filter_subset _ _)
    rw [apFree_iff hk] at hf ⊢
    rintro ⟨a, d, hd, h⟩
    refine hf ⟨M + a, d, hd, fun i hi => ?_⟩
    change M + a + i * d ∈ S
    simpa only [add_assoc] using (Finset.mem_filter.mp (h i hi)).2
  have hR : R.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn (fun x => x - M)
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      have hxN := (Finset.mem_Icc.mp (hS hxS)).2
      change x - M ∈ U
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        by rwa [show M + (x - M) = x by omega]⟩
    · intro x hx y hy he
      have hxM := (Finset.mem_filter.mp hx).2
      have hyM := (Finset.mem_filter.mp hy).2
      change x - M = y - M at he
      omega
  calc
    r k (M + N) = L.card + R.card := hcard.trans
      (Finset.card_filter_add_card_filter_not (s := S) (· ≤ M)).symm
    _ ≤ r k M + r k N := Nat.add_le_add hL (hR.trans hU)

lemma r_mul_le {k : ℕ} (hk : 1 < k) (N q : ℕ) : r k (q * N) ≤ q * r k N := by
  induction q with
  | zero =>
    simp only [zero_mul]
    obtain ⟨S, hS, -, hcard⟩ := exists_maximizer hk 0
    rw [hcard]
    simpa using Finset.card_le_card hS
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (r_add_le hk (q * N) N).trans (Nat.add_le_add_right ih _)

lemma blockDensity_antitone {k : ℕ} (hk : 1 < k) : Antitone (fun j : ℕ => (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j) := by
  intro i j hij
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hb : (r k (4 ^ (i + t)) : ℝ) ≤ (4 : ℝ) ^ t * r k (4 ^ i) := by
    exact_mod_cast (show r k (4 ^ (i + t)) ≤ 4 ^ t * r k (4 ^ i) by
      rw [pow_add, mul_comm]
      exact r_mul_le hk _ _)
  beta_reduce
  have hp : (0 : ℝ) < 4 ^ t := by positivity
  calc
    _ ≤ ((4 : ℝ) ^ t * r k (4 ^ i)) / 4 ^ (i + t) :=
      div_le_div_of_nonneg_right hb (by positivity)
    _ = _ := by rw [pow_add]; field_simp


private theorem triv {k : ℕ} (hk : 1 < k) (n : ℕ) : r k n ≤ n := by
  obtain ⟨S,hs,_,he⟩ := exists_maximizer hk n
  rw [he]; simpa using Finset.card_le_card hs

/-- Transfer a density obstruction on an arbitrary interval using full blocks
and a single remainder. -/
theorem transfer {k M N b : ℕ} (hk : 1 < k) (hM : 0 < M) (hsmall : b * r k M ≤ M)
    (hbig : b*M ≤ N) : b*r k N ≤ 2*N := by
  have hN : N/M*M + N%M = N := Nat.div_add_mod' N M
  have hr : r k N ≤ N/M*r k M + r k (N%M) := by
    calc r k N = r k (N/M*M + N%M) := congrArg _ hN.symm
         _ ≤ _ := (r_add_le hk _ _).trans (Nat.add_le_add_right (r_mul_le hk _ _) _)
  calc
    b*r k N ≤ b*(N/M*r k M+r k (N%M)) := Nat.mul_le_mul_left _ hr
    _ = N/M*(b*r k M)+b*r k (N%M) := by ring
    _ ≤ N/M*M+b*M := Nat.add_le_add (Nat.mul_le_mul_left _ hsmall)
      (Nat.mul_le_mul_left _ ((triv hk _).trans (Nat.mod_lt N hM).le))
    _ ≤ 2*N := by omega

/-- Summability of the extremal densities along powers of four is equivalent
to finding one finite interval at each dyadic density whose base-four
logarithmic lengths are summable with weights 2⁻ᵐ. -/
theorem summable_iff_finite_obstructions {k : ℕ} (hk : 1 < k) :
    Summable (fun j : ℕ => (r k (4^j) : ℝ) / (4:ℝ)^j) ↔
    ∃ M : ℕ → ℕ, (∀ m, 0 < M m ∧ 2^m*r k (M m) ≤ M m) ∧
      Summable (fun m => (Nat.clog 4 (M m) : ℝ)*(1/2:ℝ)^m) := by
  let f (j : ℕ) : ℝ := (r k (4^j) : ℝ) / (4:ℝ)^j
  have hm : Antitone f := blockDensity_antitone hk
  have h0 (j : ℕ) : 0 ≤ f j := by dsimp [f]; positivity
  have h1 (j : ℕ) : f j ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast triv hk (4^j)
  constructor
  · intro hs
    obtain ⟨L,hl,hL⟩ := (DensityThresholds.summable_iff_witness_scales hm h0 h1).mp hs
    refine ⟨fun m => 4^(L m),fun m => ⟨by positivity,?_⟩,?_⟩
    · have he : (r k (4^(L m)) : ℝ) / (4:ℝ)^(L m) ≤ (1/2:ℝ)^m := hl m
      rw [one_div,inv_pow,← one_div] at he
      have hh := (div_le_div_iff₀ (by positivity) (by positivity)).mp he
      rw [one_mul,mul_comm] at hh
      exact_mod_cast hh
    · simpa only [Nat.clog_pow 4 _ (by decide)] using hL
  · rintro ⟨M,hM,hS⟩
    let g (j : ℕ) := f j / 2
    have gm : Antitone g := fun _ _ h => div_le_div_of_nonneg_right (hm h) (by norm_num)
    have gs : Summable g := by
      apply (DensityThresholds.summable_iff_witness_scales gm (fun j => div_nonneg (h0 j) (by norm_num))
        (fun j => by dsimp [g]; linarith [h1 j])).mpr
      let L (m : ℕ) := m + Nat.clog 4 (M m)
      refine ⟨L,?_,?_⟩
      · intro m
        have hb : 2^m*M m ≤ 4^(L m) := by
          rw [show L m = m+Nat.clog 4 (M m) from rfl,pow_add]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.le_pow_clog (by decide) _)
        have hh := transfer hk (hM m).1 (hM m).2 hb
        have hh' : (2:ℝ)^m*(r k (4^(L m)) : ℝ) ≤ 2*(4:ℝ)^(L m) := by exact_mod_cast hh
        dsimp only [g,f]
        rw [one_div,inv_pow,←one_div,div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [hh']
      · have hgeom : Summable (fun m : ℕ => (m:ℝ)*(1/2:ℝ)^m) := by
          simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖(1/2:ℝ)‖ < 1 by norm_num)
        simpa only [L,Nat.cast_add,add_mul] using hgeom.add hS
    have h := gs.mul_left 2
    exact h.congr (fun j => by dsimp [g,f]; ring)

end ErdosDensityScales
