import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace DensityThresholds

private noncomputable abbrev w (m : ℕ) : ℝ := (1/2:ℝ)^m
private noncomputable def term (x : ℝ) (m : ℕ) : ℝ := if w m < x then w m else 0
private theorem geo (x : ℝ) : Summable (term x) := by
  apply Summable.of_nonneg_of_le _ _ summable_geometric_two
  · intro m; unfold term; split <;> positivity
  · intro m; unfold term; split <;> first | exact le_rfl | positivity

private theorem point (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    x ≤ ∑' m, term x m ∧ ∑' m, term x m ≤ 2*x := by
  by_cases hz : x = 0
  · subst x
    have hn (m : ℕ) : term 0 m = 0 := if_neg (not_lt_of_ge (by positivity))
    simp [hn]
  have ex : ∃ m, w m < x := exists_pow_lt_of_lt_one (lt_of_le_of_ne hx (Ne.symm hz)) (by norm_num)
  let h := Nat.find ex
  have hhit : w h < x := Nat.find_spec ex
  have hpos : 0 < h := by
    by_contra! hn
    have : h = 0 := by omega
    simp [this,w] at hhit
    linarith
  have hlow : x ≤ 2*w h := by
    have hpre := le_of_not_gt (Nat.find_min ex (show h-1 < h by omega))
    have hstep : w h = w (h-1) * (1/2:ℝ) := by
      show (1/2:ℝ)^h = _
      conv_lhs => rw [show h = (h-1)+1 by omega, pow_succ]
    linarith
  have hsum := (geo x).sum_add_tsum_nat_add h
  have pre : ∑ i ∈ Finset.range h, term x i = 0 := Finset.sum_eq_zero fun i hi =>
    if_neg (Nat.find_min ex (Finset.mem_range.mp hi))
  have post (i : ℕ) : term x (i+h) = w h * w i := by
    have hle : w (i+h) ≤ w h :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [term, if_pos (hle.trans_lt hhit)]
    exact (pow_add _ i h).trans (mul_comm _ _)
  rw [pre, zero_add] at hsum
  simp_rw [post] at hsum
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hsum
  norm_num at hsum
  constructor <;> linarith

set_option maxHeartbeats 1000000 in
/-- The first exponent where the density falls below each dyadic threshold
characterizes summability of a decreasing density. -/
theorem summable_iff_first_scales {f : ℕ → ℝ} (hm : Antitone f)
    (h0 : ∀ j, 0 ≤ f j) (h1 : ∀ j, f j ≤ 1) :
    Summable f ↔ ∃ L : ℕ → ℕ,
      (∀ m j, L m ≤ j ↔ f j ≤ (1/2:ℝ)^m) ∧
      Summable (fun m => (L m : ℝ) * (1/2:ℝ)^m) := by
  let G (z : ℕ × ℕ) := term (f z.1) z.2
  have pos : 0 ≤ G := by
    intro z; dsimp [G,term]; split <;> positivity
  have rows : Summable G ↔ Summable f := by
    rw [summable_prod_of_nonneg pos]
    constructor
    · intro h
      exact h.2.of_nonneg_of_le h0 (fun j => (point _ (h0 j) (h1 j)).1)
    · intro h
      refine ⟨fun j => geo (f j), ?_⟩
      apply Summable.of_nonneg_of_le (f := fun j => 2*f j) _ _ (h.mul_left 2)
      · intro j; exact tsum_nonneg (fun i => pos (j,i))
      · intro j; exact (point _ (h0 j) (h1 j)).2
  have cols (L : ℕ → ℕ) (hL : ∀ m j, L m ≤ j ↔ f j ≤ w m) :
      Summable G ↔ Summable (fun m => (L m : ℝ) * w m) := by
    let Q (z : ℕ × ℕ) := G (z.2,z.1)
    have swap : Summable Q ↔ Summable G := (Equiv.prodComm ℕ ℕ).summable_iff (f := G)
    rw [← swap, summable_prod_of_nonneg (show 0 ≤ Q from fun z => pos (z.2,z.1))]
    have hQ (m j : ℕ) : Q (m,j) = if j < L m then w m else 0 := by
      change (if w m < f j then _ else _) = _
      have := hL m j
      by_cases hj : j < L m
      · rw [if_pos hj, if_pos (lt_of_not_ge (fun hx => (Nat.not_le_of_lt hj) (this.mpr hx)))]
      · rw [if_neg hj, if_neg (not_lt_of_ge (this.mp (Nat.le_of_not_gt hj)))]
    have hf (m : ℕ) (j : ℕ) (hj : j ∉ Finset.range (L m)) : Q (m,j) = 0 := by
      rw [hQ, if_neg (by simpa using hj)]
    have ht (m : ℕ) : ∑' j, Q (m,j) = (L m : ℝ)*w m := by
      rw [tsum_eq_sum (hf m)]
      calc
        _ = ∑ _j ∈ Finset.range (L m), w m := Finset.sum_congr rfl (fun j hj => by rw [hQ,if_pos (Finset.mem_range.mp hj)])
        _ = _ := by simp
    simp_rw [ht]
    exact and_iff_right (fun m => summable_of_ne_finset_zero (hf m))
  constructor
  · intro h
    have existsL (m : ℕ) : ∃ j, f j ≤ w m := by
      obtain ⟨j,hj⟩ := (h.tendsto_atTop_zero.eventually_lt_const (show 0 < w m by positivity)).exists
      exact ⟨j,hj.le⟩
    let L (m : ℕ) := Nat.find (existsL m)
    have hL (m j : ℕ) : L m ≤ j ↔ f j ≤ w m :=
      ⟨fun h => (hm h).trans (Nat.find_spec (existsL m)), Nat.find_min' (existsL m)⟩
    exact ⟨L,hL,(cols L hL).mp (rows.mpr h)⟩
  · rintro ⟨L,hL,hs⟩
    exact rows.mp ((cols L hL).mpr hs)


/-- A witness at one scale per threshold suffices; it need not be the first. -/
theorem summable_iff_witness_scales {f : ℕ → ℝ} (hm : Antitone f)
    (h0 : ∀ j, 0 ≤ f j) (h1 : ∀ j, f j ≤ 1) :
    Summable f ↔ ∃ L : ℕ → ℕ, (∀ m, f (L m) ≤ (1/2:ℝ)^m) ∧
      Summable (fun m => (L m : ℝ) * (1/2:ℝ)^m) := by
  rw [summable_iff_first_scales hm h0 h1]
  constructor
  · rintro ⟨L,hl,hs⟩
    exact ⟨L,fun m => (hl m _).mp le_rfl,hs⟩
  · rintro ⟨L,hl,hs⟩
    have ex (m : ℕ) : ∃ j, f j ≤ w m := ⟨L m,hl m⟩
    let K (m : ℕ) := Nat.find (ex m)
    refine ⟨K,fun m j => ⟨fun h => (hm h).trans (Nat.find_spec (ex m)),
      Nat.find_min' (ex m)⟩,?_⟩
    apply hs.of_nonneg_of_le (fun j => by positivity)
    intro m
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.find_min' (ex m) (hl m))) (by positivity)
end DensityThresholds
