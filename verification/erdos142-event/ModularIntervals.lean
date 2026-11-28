import ShortIntervals
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic

namespace ShortIntervals

local notation "r" => Set.IsAPOfLengthFree.maxCard

/-- Disjoint consecutive blocks force at least floor(N/k) omissions. -/
theorem block_omissions {k : ℕ} (hk : 1 < k) (N : ℕ) :
    r k N + N/k ≤ N := by
  classical
  obtain ⟨S,hs,hf,he⟩ := exists_maximizer hk N
  have missing (t : Fin (N/k)) : ∃ i < k, t.val*k+1+i ∉ S := by
    by_contra! hh
    apply (apFree_iff hk).mp hf
    exact ⟨t.val*k+1,1,by decide,fun i hi => by simpa using hh i hi⟩
  choose i hi hm using missing
  let g (t : Fin (N/k)) := t.val*k+1+i t
  have hlt {s t : Fin (N/k)} (hst : s < t) : g s < g t := by
    have hb := Nat.mul_le_mul_right k (show s.val+1 ≤ t.val from hst)
    dsimp [g]
    rw [Nat.add_mul,one_mul] at hb
    have := hi s
    omega
  have hinj : Function.Injective g := StrictMono.injective (fun _ _ h => hlt h)
  have hsub : Finset.univ.image g ⊆ Finset.Icc 1 N \ S := by
    intro b hb
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hb
    apply Finset.mem_sdiff.mpr
    have hh := Nat.mul_le_mul_right k (show t.val+1 ≤ N/k from t.isLt)
    rw [Nat.add_mul, one_mul] at hh
    have := Nat.div_mul_le_self N k
    have := hi t
    exact ⟨Finset.mem_Icc.mpr ⟨by dsimp [g];omega,by dsimp [g];omega⟩,hm t⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
    Finset.card_sdiff_of_subset hs] at hcard
  have := Finset.card_le_card hs
  simp at hcard this
  omega

/-- A block of q terms in a coprime-step progression contains a multiple of q. -/
theorem multiple_in_progression {q d : ℕ} (hq : 0 < q) (hcop : d.Coprime q) (a : ℕ) :
    ∃ i < q, q ∣ a+i*d := by
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime d q).mpr hcop
  let x : ZMod q := -(a : ZMod q) * ↑u⁻¹
  refine ⟨x.val, x.val_lt, ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [ZMod.natCast_zmod_val, ← hu]
  simp [x,mul_assoc]

/-- Removing multiples of q gives a progression-free set under the displayed bound. -/
theorem modular_lower {k q N : ℕ} (hk : 1 < k) (hq : 1 < q) (hqk : q ≤ k)
    (hN : N ≤ q.minFac * (k-1)) : N - N/q ≤ r k N := by
  let I := Finset.Icc 1 N
  let B := (Finset.range (N+1)).filter (fun z => z ≠ 0 ∧ q ∣ z)
  have hB : B ⊆ I := by
    intro z hz
    obtain ⟨hr,hn,_⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_Icc.mpr ⟨by omega,Nat.le_of_lt_succ (Finset.mem_range.mp hr)⟩
  let S := I \ B
  have hf : (S : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff hk).mpr
    rintro ⟨a,d,hd,ht⟩
    have term (i : ℕ) (hi : i < k) := Finset.mem_sdiff.mp (ht i hi)
    have hstart := (Finset.mem_Icc.mp (term 0 (by omega)).1).1
    simp only [zero_mul,add_zero] at hstart
    have hend := (Finset.mem_Icc.mp (term (k-1) (by omega)).1).2
    have hsmall : d < q.minFac := by
      by_contra! hh
      have := Nat.mul_le_mul_left (k-1) hh
      rw [Nat.mul_comm q.minFac] at hN
      omega
    obtain ⟨i,hi,hdiv⟩ := multiple_in_progression (by omega : 0 < q)
      (Nat.coprime_of_lt_minFac hd.ne' hsmall).symm a
    have hh := term i (hi.trans_le hqk)
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hh.1
    exact hh.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,hdiv⟩)
  have hb := le_extremal (Finset.sdiff_subset : S ⊆ I) hf
  simpa [S,Finset.card_sdiff_of_subset hB,I,B,Nat.card_multiples'] using hb

theorem exact_through_minFac {k N : ℕ} (hk : 1 < k) (hN : N ≤ k.minFac*(k-1)) :
    r k N = N-N/k := by
  have := modular_lower hk hk le_rfl hN
  have := block_omissions hk N
  omega

theorem prime_length {p N : ℕ} (hp : p.Prime) (hN : N ≤ p*(p-1)) :
    r p N = N-N/p := by
  apply exact_through_minFac hp.one_lt
  simpa [hp.minFac_eq] using hN

end ShortIntervals
