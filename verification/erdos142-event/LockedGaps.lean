import ModularIntervals
import ErdosDensityScales
import Mathlib.Data.Nat.Factorization.Basic

namespace ShortIntervals

/-- Each disjoint block of k consecutive integers contains a missing point. -/
theorem missing_in_blocks {A : Finset ℕ} {k : ℕ} (hk : 1 < k)
    (hf : (A : Set ℕ).IsAPOfLengthFree k) (offset m : ℕ) :
    m ≤ ((Finset.Icc (offset+1) (offset+m*k)) \ A).card := by
  classical
  have missing (t : Fin m) : ∃ i < k, offset+t.val*k+1+i ∉ A := by
    by_contra! hh
    exact (apFree_iff hk).mp hf ⟨offset+t.val*k+1,1,by decide,fun i hi => by simpa using hh i hi⟩
  choose i hi hm using missing
  let g (t : Fin m) := offset+t.val*k+1+i t
  have hmono : StrictMono g := by
    intro s t hst
    have hb := Nat.mul_le_mul_right k (show s.val+1 ≤ t.val from hst)
    rw [Nat.add_mul,one_mul] at hb
    dsimp [g]
    have := hi s
    omega
  have hsub : Finset.univ.image g ⊆ Finset.Icc (offset+1) (offset+m*k) \ A := by
    intro x hx
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
    have hb := Nat.mul_le_mul_right k (show t.val+1 ≤ m from t.isLt)
    rw [Nat.add_mul,one_mul] at hb
    have := hi t
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [g];omega,by dsimp [g];omega⟩,hm t⟩
  simpa [Finset.card_image_of_injective _ hmono.injective] using Finset.card_le_card hsub

/-- In [1,mk-1], omitting any nonmultiple of k costs one extra omission.
There are disjoint complete k-blocks on both sides of the gap containing y. -/
theorem extra_omission {A : Finset ℕ} {k m y : ℕ} (hk : 1 < k)
    (hf : (A : Set ℕ).IsAPOfLengthFree k) (hy : y < m*k)
    (hdiv : ¬ k ∣ y) (hout : y ∉ A) :
    m ≤ (Finset.Icc 1 (m*k-1) \ A).card := by
  classical
  let c := y/k
  have hc : c < m := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).2 hy
  have hpos : 0 < y%k := Nat.pos_of_ne_zero (fun h => hdiv (Nat.dvd_of_mod_eq_zero h))
  have hmod := Nat.mod_lt y (by omega : 0 < k)
  have he : c*k+y%k=y := by simpa [c,Nat.mul_comm] using Nat.div_add_mod y k
  have hyg : c*k < y := by omega
  have hyu : y < c*k+k := by omega
  let L := Finset.Icc 1 (c*k) \ A
  let R := Finset.Icc (c*k+k) (m*k-1) \ A
  have hl : c ≤ L.card := by simpa [L] using missing_in_blocks hk hf 0 c
  have muladd : (c+1)*k+(m-(c+1))*k=m*k := by
    rw [← Nat.add_mul]; congr 1;omega
  rw [Nat.add_mul,one_mul] at muladd
  have hr : m-(c+1) ≤ R.card := by
    have h := missing_in_blocks hk hf (c*k+k-1) (m-(c+1))
    simpa only [show c*k+k-1+1=c*k+k by omega,
      show c*k+k-1+(m-(c+1))*k=m*k-1 by omega] using h
  have dis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2
    have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx').1).1
    omega
  have hyout : y ∉ L ∪ R := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp h).1).2; omega
    · have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp h).1).1; omega
  have hsub : insert y (L ∪ R) ⊆ Finset.Icc 1 (m*k-1) \ A := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hout⟩
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp h
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hm
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨h1,by omega⟩, hn⟩
    · obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp h
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hm
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,h2⟩, hn⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hyout,Finset.card_union_of_disjoint dis] at this
  omega

/-- The usual floor(N/k) bound necessarily loses at least one omission
at every endpoint N=m*k-1 with m at least the least prime factor of k. -/
theorem locked_endpoint {k m : ℕ} (hk : 1 < k) (hm : k.minFac ≤ m) :
    Set.IsAPOfLengthFree.maxCard k (m*k-1) + m ≤ m*k-1 := by
  obtain ⟨A,hA,hf,he⟩ := exists_maximizer hk (m*k-1)
  have hp := Nat.minFac_prime (by omega : k ≠ 1)
  obtain ⟨i,hi,hout⟩ : ∃ i < k, 1+i*k.minFac ∉ A := by
    by_contra! h
    exact (apFree_iff hk).mp hf ⟨1,k.minFac,hp.pos,fun i hi => h i hi⟩
  have hdiv : ¬ k ∣ 1+i*k.minFac := by
    intro h
    have h' := dvd_trans (Nat.minFac_dvd k) h
    have hd : k.minFac ∣ i*k.minFac := dvd_mul_left _ _
    have := (Nat.dvd_add_iff_left hd).mpr h'
    exact hp.not_dvd_one this
  have hy : 1+i*k.minFac < m*k := by
    have h1 := Nat.mul_le_mul_right k.minFac (show i+1 ≤ k by omega)
    have h2 := Nat.mul_le_mul_right k hm
    rw [Nat.add_mul,one_mul,Nat.mul_comm k k.minFac] at h1
    have := hp.one_lt
    omega
  have hc := extra_omission hk hf hy hdiv hout
  rw [Finset.card_sdiff_of_subset hA] at hc
  have hb := Finset.card_le_card hA
  simp at hc hb
  omega

/-- At the last point before a k-block, equality in the elementary omission bound
occurs exactly before the least-prime-factor threshold. -/
theorem endpoint_equality_iff {k m : ℕ} (hk : 1 < k) (hm : 0 < m) :
    Set.IsAPOfLengthFree.maxCard k (m*k-1) = m*(k-1) ↔ m < k.minFac := by
  have hkm := Nat.mul_pos hm (by omega : 0 < k)
  have he : m*(k-1)+m = m*k := by
    simpa only [Nat.mul_add, Nat.mul_one] using
      congrArg (m * ·) (Nat.sub_add_cancel (by omega : 1 ≤ k))
  constructor
  · intro h
    by_contra! hp
    have := locked_endpoint hk hp
    omega
  · intro h
    have hmk := Nat.mul_le_mul_right k (show m+1 ≤ k.minFac from h)
    rw [Nat.add_mul,one_mul] at hmk
    have hp := Nat.minFac_le (by omega : 0 < k)
    have hbase : k.minFac*(k-1)+k.minFac = k.minFac*k := by
      have h' := congrArg (k.minFac * ·) (Nat.sub_add_cancel (by omega : 1 ≤ k))
      simpa only [Nat.mul_add,Nat.mul_one] using h'
    have hn : m*k-1 ≤ k.minFac*(k-1) := by omega
    rw [exact_through_minFac hk hn]
    have heq : (m*k-1)/k=m-1 := by
      apply Nat.div_eq_of_lt_le
      · have h' := congrArg (· * k) (Nat.sub_add_cancel (show 1 ≤ m from hm))
        simp only [Nat.add_mul,one_mul] at h'
        omega
      · rw [Nat.sub_add_cancel hm]; omega
    rw [heq]
    omega

/-- Concatenate the improved blocks and apply the ordinary bound to the remainder. -/
theorem repeated_locked_bound {k m : ℕ} (hk : 1 < k) (hm : k.minFac ≤ m) (N : ℕ) :
    let L := m*k-1
    Set.IsAPOfLengthFree.maxCard k N + (N/L)*m + (N%L)/k ≤ N := by
  let L := m*k-1
  change Set.IsAPOfLengthFree.maxCard k N + (N/L)*m + (N%L)/k ≤ N
  have hdec : (N/L)*L+N%L=N := by simpa [Nat.mul_comm] using Nat.div_add_mod N L
  have hsum := ErdosDensityScales.r_add_le hk ((N/L)*L) (N%L)
  rw [hdec] at hsum
  have hmul := ErdosDensityScales.r_mul_le hk L (N/L)
  have hgood := Nat.mul_le_mul_left (N/L) (locked_endpoint hk hm)
  change N/L*(Set.IsAPOfLengthFree.maxCard k L + m) ≤ N/L*L at hgood
  rw [Nat.mul_add] at hgood
  have hrem := block_omissions hk (N%L)
  omega

end ShortIntervals
