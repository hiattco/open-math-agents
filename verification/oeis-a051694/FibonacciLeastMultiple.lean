import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The least positive Fibonacci multiple of a modulus

Companion lemmas for the conjecture recorded by Michel Marcus in OEIS A051694.
The period bound follows by applying the pigeonhole principle to pairs of
consecutive Fibonacci residues. The divisibility result follows from the
Fibonacci gcd identity. The lifting congruence in the final section gives
the two possibilities for the rank of apparition modulo the square of a prime.

Source: https://oeis.org/A051694
-/

namespace FibonacciDivisibilityPeriod

private def pair (m n : ℕ) : ZMod m × ZMod m :=
  (Nat.fib n, Nat.fib (n+1))

private def step (m : ℕ) (p : ZMod m × ZMod m) : ZMod m × ZMod m :=
  (p.2, p.1 + p.2)

private theorem step_injective (m : ℕ) : Function.Injective (step m) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have hbd : b = d := congrArg Prod.fst h
  have hs : a+b = c+d := congrArg Prod.snd h
  subst d
  exact Prod.ext (add_right_cancel hs) rfl

private theorem pair_succ (m n : ℕ) : pair m (n+1) = step m (pair m n) := by
  simp [pair,step,Nat.fib_add_two]

private theorem pair_cancel (m n d : ℕ) :
    pair m n = pair m (d+n) → pair m 0 = pair m d := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    change pair m (n+1) = pair m ((d+n)+1) at h
    rw [pair_succ m n, pair_succ m (d+n)] at h
    exact ih (step_injective m h)

/-- Some positive Fibonacci index at most the square of the modulus resets the
pair of consecutive residues to its initial value. -/
theorem exists_return (m : ℕ) (hm : 0 < m) :
    ∃ k : ℕ, 0 < k ∧ k ≤ m^2 ∧ m ∣ Nat.fib k ∧ Nat.fib (k+1) ≡ 1 [MOD m] := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let f (i : Fin (m^2+1)) := pair m i.val
  have hc : Fintype.card (ZMod m × ZMod m) < Fintype.card (Fin (m^2+1)) := by
    simp [Fintype.card_prod, ZMod.card, pow_two]
  obtain ⟨i,j,hne,hij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  have hord : ∃ a b : Fin (m^2+1), a < b ∧ f a = f b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i,j,h,hij⟩
    · exact ⟨j,i,h,hij.symm⟩
  obtain ⟨a,b,hab,hpair⟩ := hord
  let k := b.val-a.val
  have hab' : a.val < b.val := hab
  have he : k + a.val = b.val := Nat.sub_add_cancel hab'.le
  have hreturn := pair_cancel m a.val k (by simpa only [he] using hpair)
  have hf : (Nat.fib k : ZMod m) = 0 := by simpa [pair] using congrArg Prod.fst hreturn.symm
  have hg : (Nat.fib (k+1) : ZMod m) = (1 : ℕ) := by
    simpa [pair] using congrArg Prod.snd hreturn.symm
  exact ⟨k, Nat.sub_pos_of_lt hab', (Nat.sub_le _ _).trans (by omega),
    (ZMod.natCast_eq_zero_iff _ _).mp hf, (ZMod.natCast_eq_natCast_iff ..).mp hg⟩

theorem exists_pos_dvd_fib (m : ℕ) (hm : 0 < m) :
    ∃ k : ℕ, 0 < k ∧ k ≤ m^2 ∧ m ∣ Nat.fib k := by
  obtain ⟨k,hk,hle,hd,_⟩ := exists_return m hm
  exact ⟨k,hk,hle,hd⟩

/-- A return of the initial pair is a period from index zero. -/
theorem exists_period (m : ℕ) (hm : 0 < m) :
    ∃ k : ℕ, 0 < k ∧ k ≤ m^2 ∧ ∀ n, Nat.fib (k+n) ≡ Nat.fib n [MOD m] := by
  obtain ⟨k,hk,hsize,hzero,hone⟩ := exists_return m hm
  have he : pair m k = pair m 0 := by
    apply Prod.ext
    · simpa [pair] using (ZMod.natCast_eq_zero_iff _ _).mpr hzero
    · simpa [pair] using (ZMod.natCast_eq_natCast_iff ..).mpr hone
  have all_eq (n : ℕ) : pair m (k+n) = pair m n := by
    induction n with
    | zero => simpa using he
    | succ n ih =>
      change pair m ((k+n)+1) = pair m (n+1)
      rw [pair_succ m (k+n), pair_succ m n, ih]
  exact ⟨k,hk,hsize,fun n => (ZMod.natCast_eq_natCast_iff ..).mp (congrArg Prod.fst (all_eq n))⟩


end FibonacciDivisibilityPeriod

namespace OMA.FibonacciMultipleWitness

def positiveFibonacciMultiples (p : ℕ) : Set ℕ :=
  {a | 0 < a ∧ p ∣ a ∧ ∃ k : ℕ, a = Nat.fib k}

/-- The least positive Fibonacci multiple of p divides every other one. -/
theorem least_dvd {p a b : ℕ}
    (ha : IsLeast (positiveFibonacciMultiples p) a)
    (hb : b ∈ positiveFibonacciMultiples p) : a ∣ b := by
  obtain ⟨haPos, hpa, i, hi⟩ := ha.1
  obtain ⟨_, hpb, j, hj⟩ := hb
  have hg : a.gcd b ∈ positiveFibonacciMultiples p :=
    ⟨Nat.gcd_pos_of_pos_left _ haPos, Nat.dvd_gcd hpa hpb, i.gcd j, by rw [hi, hj, Nat.fib_gcd]⟩
  have hga : a = a.gcd b := le_antisymm (ha.2 hg) (Nat.le_of_dvd haPos (Nat.gcd_dvd_left ..))
  exact hga ▸ Nat.gcd_dvd_right a b

/-- A single Fibonacci multiple with exact p-divisibility suffices for the least one. -/
theorem least_iff_witness (p : ℕ) :
    (∃ a : ℕ, IsLeast (positiveFibonacciMultiples p) a ∧ ¬ p ^ 2 ∣ a) ↔
    ∃ k : ℕ, p ∣ Nat.fib k ∧ ¬ p ^ 2 ∣ Nat.fib k := by
  classical
  constructor
  · rintro ⟨a, ha, hsq⟩
    obtain ⟨_, hd, k, rfl⟩ := ha.1
    exact ⟨k, hd, hsq⟩
  · rintro ⟨k, hd, hsq⟩
    have hpos : 0 < Nat.fib k := Nat.pos_of_ne_zero (fun h => hsq (h ▸ dvd_zero _))
    have hk : Nat.fib k ∈ positiveFibonacciMultiples p := ⟨hpos, hd, k, rfl⟩
    have hex : ∃ a, a ∈ positiveFibonacciMultiples p := ⟨_, hk⟩
    have hleast : IsLeast (positiveFibonacciMultiples p) (Nat.find hex) :=
      ⟨Nat.find_spec hex, fun _ hb => Nat.find_min' hex hb⟩
    exact ⟨_, hleast, fun h => hsq (h.trans (least_dvd hleast hk))⟩



/-- The original conjecture at a fixed positive modulus is equivalent to finding an
index at most the square of that modulus where divisibility holds exactly once. -/
theorem least_iff_bounded_witness (p : ℕ) (hp : 0 < p) :
    (∃ a : ℕ, IsLeast (positiveFibonacciMultiples p) a ∧ ¬ p ^ 2 ∣ a) ↔
    ∃ k : ℕ, 0 < k ∧ k ≤ p ^ 2 ∧ p ∣ Nat.fib k ∧ ¬ p ^ 2 ∣ Nat.fib k := by
  classical
  constructor
  · rintro ⟨a, ha, hsq⟩
    obtain ⟨n, hn, hnb, hd⟩ := FibonacciDivisibilityPeriod.exists_pos_dvd_fib p hp
    have hex : ∃ j : ℕ, 0 < j ∧ p ∣ Nat.fib j := ⟨n, hn, hd⟩
    let k := Nat.find hex
    have hk : 0 < k ∧ p ∣ Nat.fib k := Nat.find_spec hex
    have hmin : IsLeast (positiveFibonacciMultiples p) (Nat.fib k) := by
      refine ⟨⟨Nat.fib_pos.mpr hk.1, hk.2, k, rfl⟩, ?_⟩
      rintro b ⟨hb, hpb, j, rfl⟩
      exact Nat.fib_mono (Nat.find_min' hex ⟨Nat.fib_pos.mp hb, hpb⟩)
    exact ⟨k, hk.1, (Nat.find_min' hex ⟨hn, hd⟩).trans hnb, hk.2, (ha.unique hmin) ▸ hsq⟩
  · rintro ⟨k, _, _, hd, hsq⟩
    exact (least_iff_witness p).mpr ⟨k, hd, hsq⟩


end OMA.FibonacciMultipleWitness

namespace FibonacciLifting
open Nat

private theorem fib_add_balanced (n r : ℕ) :
    fib (n+r) + fib n * fib r = fib n * fib (r+1) + fib (n+1) * fib r := by
  cases r with
  | zero => simp
  | succ r =>
    change fib (n+r+1) + fib n * fib (r+1) = fib n * fib (r+2) + fib (n+1) * fib (r+1)
    rw [fib_add, fib_add_two]
    ring

private theorem shift {R : Type*} [CommRing R] (n r : ℕ) :
    (fib (n+r) : R) = (fib n : R) * ((fib (r+1) : R) - fib r) + (fib (n+1) : R) * fib r := by
  have he := congrArg (Nat.cast : ℕ → R) (fib_add_balanced n r)
  push_cast at he
  linear_combination he

private theorem shift_succ {R : Type*} [CommRing R] (n r : ℕ) :
    (fib (n+r+1) : R) = (fib n : R) * fib r + (fib (n+1) : R) * fib (r+1) := by
  simpa only [cast_add,cast_mul] using congrArg (Nat.cast : ℕ → R) (fib_add n r)

/-- In a commutative ring where F_r² vanishes, the Fibonacci pair at multiples
of r has a first-order expansion. -/
theorem fib_multiple_pair {R : Type*} [CommRing R] (r : ℕ) (h : (fib r : R)^2 = 0)
    (k : ℕ) :
    (fib ((k+1)*r) : R) = ((k : R)+1) * fib r * (fib (r+1) : R)^k ∧
    (fib ((k+1)*r+1) : R) = (fib (r+1) : R)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (k+1+1)*r = (k+1)*r+r := Nat.succ_mul _ _
    rw [hmul]
    constructor
    · rw [shift ((k+1)*r) r, ih.1, ih.2, pow_succ]
      push_cast
      linear_combination - ((k : R)+1) * (fib (r+1) : R)^k * h
    · rw [shift_succ ((k+1)*r) r, ih.1, ih.2, pow_succ (fib (r+1) : R) (k+1)]
      linear_combination ((k : R)+1) * (fib (r+1) : R)^k * h

/-- The Fibonacci lifting congruence, with all positive multipliers k. -/
theorem fib_multiple_mod_square (r k : ℕ) (hk : 0 < k) :
    fib (k*r) ≡ k*fib r*fib (r+1)^(k-1) [MOD (fib r)^2] := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hsq : (fib r : ZMod ((fib r)^2))^2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simpa using (fib_multiple_pair r hsq j).1

/-- Once p divides F_r, the next power of p enters F_(kr) exactly when it
was already present at r or the index multiplier supplies p. -/
theorem prime_square_dvd_fib_mul {p r k : ℕ} (hp : p.Prime) (hr : p ∣ fib r) :
    p^2 ∣ fib (k*r) ↔ p ∣ k ∨ p^2 ∣ fib r := by
  by_cases hk : k = 0
  · simp [hk]
  have hc := (fib_multiple_mod_square r k (Nat.pos_of_ne_zero hk)).dvd_iff (pow_dvd_pow_of_dvd hr 2)
  rw [hc]
  have hcop : p.Coprime (fib (r+1)) :=
    Nat.Coprime.coprime_dvd_left hr (fib_coprime_fib_succ r)
  have hcop' := (hcop.pow_left 2).pow_right (k-1)
  have hdrop : p^2 ∣ k * fib r * fib (r+1)^(k-1) ↔ p^2 ∣ k * fib r :=
    ⟨hcop'.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩
  rw [hdrop]
  obtain ⟨q,hq⟩ := hr
  rw [hq,pow_two,show k*(p*q) = p*(k*q) by ring,
    Nat.mul_dvd_mul_iff_left hp.pos, Nat.mul_dvd_mul_iff_left hp.pos, hp.dvd_mul]

/-- The first positive index at which m divides F_r divides every such index. -/
theorem rank_dvd_of_dvd_fib {m r n : ℕ}
    (hr : IsLeast {j : ℕ | 0 < j ∧ m ∣ fib j} r) (hn : m ∣ fib n) : r ∣ n := by
  have hg : m ∣ fib (r.gcd n) := by
    rw [fib_gcd]
    exact Nat.dvd_gcd hr.1.2 hn
  have hmin := hr.2 ⟨Nat.gcd_pos_of_pos_left n hr.1.1,hg⟩
  have he : r = r.gcd n := le_antisymm hmin (Nat.le_of_dvd hr.1.1 (Nat.gcd_dvd_left ..))
  exact he ▸ Nat.gcd_dvd_right r n

/-- The rank of apparition modulo p² equals either the rank r modulo p or p*r,
according as p² already divides the initial Fibonacci multiple. -/
theorem prime_square_rank {p r : ℕ} (hp : p.Prime)
    (hr : IsLeast {j : ℕ | 0 < j ∧ p ∣ fib j} r) :
    IsLeast {j : ℕ | 0 < j ∧ p^2 ∣ fib j} (if p^2 ∣ fib r then r else p*r) := by
  have hsmall : p ∣ p^2 := by rw [pow_two]; exact dvd_mul_right _ _
  split_ifs with h
  · exact ⟨⟨hr.1.1,h⟩, fun j hj => hr.2 ⟨hj.1,hsmall.trans hj.2⟩⟩
  · refine ⟨⟨Nat.mul_pos hp.pos hr.1.1, (prime_square_dvd_fib_mul hp hr.1.2).mpr (Or.inl dvd_rfl)⟩,?_⟩
    intro j hj
    obtain ⟨k,hk⟩ := rank_dvd_of_dvd_fib hr (hsmall.trans hj.2)
    rw [mul_comm] at hk
    have hkpos : 0 < k := by
      by_contra! hz
      have : k = 0 := by omega
      exact hj.1.ne' (by simpa [this] using hk)
    have hdiv : p ∣ k := ((prime_square_dvd_fib_mul hp hr.1.2).mp (hk ▸ hj.2)).resolve_right h
    rw [hk]
    exact Nat.mul_le_mul_right r (Nat.le_of_dvd hkpos hdiv)


end FibonacciLifting
