import LockedGaps

namespace ShortIntervals

/-- A shortfall of s positions at the right end moves the right blocks left by s.
An omitted y outside those blocks still forces one extra omission. -/
theorem trimmed_extra_omission {A : Finset ℕ} {k m y s : ℕ} (hk : 1 < k)
    (hf : (A : Set ℕ).IsAPOfLengthFree k) (hy : y < m*k)
    (hdiv : ¬ k ∣ y) (hslack : y%k+s<k) (hout : y ∉ A) :
    m ≤ (Finset.Icc 1 (m*k-1-s) \ A).card := by
  classical
  let c := y/k
  have hc : c < m := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).2 hy
  have hpos : 0 < y%k := Nat.pos_of_ne_zero (fun h => hdiv (Nat.dvd_of_mod_eq_zero h))
  have hmod := Nat.mod_lt y (by omega : 0 < k)
  have he : c*k+y%k=y := by simpa [c,Nat.mul_comm] using Nat.div_add_mod y k
  have hyg : c*k < y := by omega
  have hyu : y+s < c*k+k := by omega
  let L := Finset.Icc 1 (c*k) \ A
  let R := Finset.Icc (c*k+k-s) (m*k-1-s) \ A
  have hl : c ≤ L.card := by simpa [L] using missing_in_blocks hk hf 0 c
  have muladd : (c+1)*k+(m-(c+1))*k=m*k := by
    rw [← Nat.add_mul]; congr 1;omega
  rw [Nat.add_mul,one_mul] at muladd
  have hr : m-(c+1) ≤ R.card := by
    have h := missing_in_blocks hk hf (c*k+k-s-1) (m-(c+1))
    simpa only [show c*k+k-s-1+1=c*k+k-s by omega,
      show c*k+k-s-1+(m-(c+1))*k=m*k-1-s by omega] using h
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
  have hsub : insert y (L ∪ R) ⊆ Finset.Icc 1 (m*k-1-s) \ A := by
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

/-- The point 1+i*p is early enough in its k-block to survive a trim of p-2,
where p divides k. -/
private theorem residue_room {k p : ℕ} (hp : 1 < p) (hd : p ∣ k) (hk : 0 < k) (i : ℕ) :
    (1+i*p)%k ≠ 0 ∧ (1+i*p)%k+(p-2)<k := by
  let r := (1+i*p)%k
  have hr : r < k := Nat.mod_lt _ hk
  have he : r%p=1 := by
    dsimp [r]
    rw [Nat.mod_mod_of_dvd _ hd]
    simp [Nat.add_mod, Nat.mod_eq_of_lt hp]
  have hr' : r/p*p+1=r := by
    have := Nat.div_add_mod r p
    rwa [Nat.mul_comm,he] at this
  obtain ⟨q,hq⟩ := hd
  have hq' : r/p < q := by
    by_contra! h
    have := Nat.mul_le_mul_right p h
    rw [Nat.mul_comm p q] at hq
    omega
  have hl := Nat.mul_le_mul_right p (show r/p+1 ≤ q from hq')
  rw [Nat.add_mul,one_mul] at hl
  rw [Nat.mul_comm p q] at hq
  change r ≠ 0 ∧ r+(p-2)<k
  omega

/-- The elementary block bound has at least one extra omission throughout the
last p-1 positions before mk, for every m≥p=minFac(k). -/
theorem trimmed_endpoint {k m s : ℕ} (hk : 1 < k) (hm : k.minFac ≤ m)
    (hs : s ≤ k.minFac-2) :
    Set.IsAPOfLengthFree.maxCard k (m*k-1-s) + m ≤ m*k-1-s := by
  obtain ⟨A,hA,hf,he⟩ := exists_maximizer hk (m*k-1-s)
  have hp := Nat.minFac_prime (by omega : k ≠ 1)
  obtain ⟨i,hi,hout⟩ : ∃ i < k, 1+i*k.minFac ∉ A := by
    by_contra! h
    exact (apFree_iff hk).mp hf ⟨1,k.minFac,hp.pos,fun i hi => h i hi⟩
  have hroom := residue_room hp.one_lt (Nat.minFac_dvd k) (by omega) i
  have hdiv : ¬ k ∣ 1+i*k.minFac := fun h => hroom.1 (Nat.mod_eq_zero_of_dvd h)
  have hy : 1+i*k.minFac < m*k := by
    have h1 := Nat.mul_le_mul_right k.minFac (show i+1 ≤ k by omega)
    have h2 := Nat.mul_le_mul_right k hm
    rw [Nat.add_mul,one_mul,Nat.mul_comm k k.minFac] at h1
    have := hp.one_lt
    omega
  have hc := trimmed_extra_omission (s:=s) hk hf hy hdiv (by omega) hout
  rw [Finset.card_sdiff_of_subset hA] at hc
  have hb := Finset.card_le_card hA
  simp at hc hb
  omega

/-- The first failure of the contiguous-block formula occurs immediately after
p(k-1); the previous construction attains the formula at every earlier N. -/
theorem first_failure {k : ℕ} (hk : 1 < k) :
    let n := k.minFac*(k-1)+1
    Set.IsAPOfLengthFree.maxCard k n < n-n/k := by
  let p := k.minFac
  change Set.IsAPOfLengthFree.maxCard k (p*(k-1)+1) < p*(k-1)+1-(p*(k-1)+1)/k
  have hp : 1 < p := (Nat.minFac_prime (by omega : k ≠ 1)).one_lt
  have hpk : p ≤ k := Nat.minFac_le (by omega)
  have he : p*(k-1)+p=p*k := by
    simpa only [Nat.mul_add, Nat.mul_one] using congrArg (p * ·) (Nat.sub_add_cancel (by omega : 1 ≤ k))
  have he' : (p-1)*k+k=p*k := by
    simpa only [Nat.add_mul,one_mul] using congrArg (· * k) (Nat.sub_add_cancel (by omega : 1 ≤ p))
  have hn : p*k-1-(p-2)=p*(k-1)+1 := by omega
  have h := trimmed_endpoint (k:=k) (m:=p) (s:=p-2) hk le_rfl le_rfl
  rw [hn] at h
  have hq : (p*(k-1)+1)/k = p-1 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ p)];omega
  rw [hq]
  omega

theorem least_block_failure {k : ℕ} (hk : 1 < k) :
    IsLeast {n : ℕ | Set.IsAPOfLengthFree.maxCard k n < n-n/k} (k.minFac*(k-1)+1) := by
  refine ⟨first_failure hk,?_⟩
  intro n hn
  change Set.IsAPOfLengthFree.maxCard k n < n-n/k at hn
  by_contra! h
  rw [exact_through_minFac hk (by omega)] at hn
  omega

/-- The first lost point is a plateau: the extremal cardinality is exactly
the same on the last interval attaining the bound and the first one missing it. -/
theorem first_failure_exact {k : ℕ} (hk : 1 < k) :
    let a := k.minFac*(k-1)
    Set.IsAPOfLengthFree.maxCard k (a+1) = a-a/k := by
  let p := k.minFac
  let a := p*(k-1)
  change Set.IsAPOfLengthFree.maxCard k (a+1) = a-a/k
  have hprev : Set.IsAPOfLengthFree.maxCard k a=a-a/k := exact_through_minFac hk le_rfl
  obtain ⟨S,hs,hf,he⟩ := exists_maximizer hk a
  have hlo := le_extremal (hs.trans (Finset.Icc_subset_Icc (by decide : 1 ≤ 1) (Nat.le_succ a))) hf
  have hp : 1 < p := (Nat.minFac_prime (by omega : k ≠ 1)).one_lt
  have hpk : p ≤ k := Nat.minFac_le (by omega)
  have hm : a+p=p*k := by
    simpa only [a,Nat.mul_add, Nat.mul_one] using congrArg (p * ·) (Nat.sub_add_cancel (by omega : 1 ≤ k))
  have he' : (p-1)*k+k=p*k := by
    simpa only [Nat.add_mul,one_mul] using congrArg (· * k) (Nat.sub_add_cancel (by omega : 1 ≤ p))
  have hq (i : ℕ) (hi : i ≤ 1) : (a+i)/k=p-1 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ p)];omega
  have hi := first_failure hk
  change Set.IsAPOfLengthFree.maxCard k (a+1) < a+1-(a+1)/k at hi
  have hsame : (a+1)/k=a/k := by simpa using (hq 1 le_rfl).trans (hq 0 (by decide)).symm
  rw [hsame] at hi
  have hsmall := Nat.div_le_self a k
  change S.card ≤ Set.IsAPOfLengthFree.maxCard k (a+1) at hlo
  omega

/-- The shortest improved block has length p(k-1)+1 and forces exactly p omissions. -/
theorem sharp_block_card {k : ℕ} (hk : 1 < k) :
    let L := k.minFac*(k-1)+1
    Set.IsAPOfLengthFree.maxCard k L+k.minFac = L := by
  let p := k.minFac
  let a := p*(k-1)
  have hp : 1 < p := (Nat.minFac_prime (by omega : k ≠ 1)).one_lt
  have hpk : p ≤ k := Nat.minFac_le (by omega)
  have he : a+p=p*k := by
    simpa only [a,Nat.mul_add,Nat.mul_one] using congrArg (p * ·) (Nat.sub_add_cancel (by omega : 1 ≤ k))
  have he' : (p-1)*k+k=p*k := by
    simpa only [Nat.add_mul,one_mul] using congrArg (· * k) (Nat.sub_add_cancel (by omega : 1 ≤ p))
  have hq : a/k=p-1 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ p)];omega
  change Set.IsAPOfLengthFree.maxCard k (a+1)+p=a+1
  have h := first_failure_exact hk
  change Set.IsAPOfLengthFree.maxCard k (a+1) = a-a/k at h
  have := Nat.div_le_self a k
  omega

theorem tile_sharp_block {k : ℕ} (hk : 1 < k) (N : ℕ) :
    let L := k.minFac*(k-1)+1
    Set.IsAPOfLengthFree.maxCard k N + (N/L)*k.minFac + (N%L)/k ≤ N := by
  let L := k.minFac*(k-1)+1
  change Set.IsAPOfLengthFree.maxCard k N + (N/L)*k.minFac + (N%L)/k ≤ N
  have hdec : (N/L)*L+N%L=N := by simpa [Nat.mul_comm] using Nat.div_add_mod N L
  have hsum := ErdosDensityScales.r_add_le hk ((N/L)*L) (N%L)
  rw [hdec] at hsum
  have hmul := ErdosDensityScales.r_mul_le hk L (N/L)
  have h := sharp_block_card hk
  change Set.IsAPOfLengthFree.maxCard k L+k.minFac=L at h
  have hh := congrArg (N/L * ·) h
  simp only [Nat.mul_add] at hh
  have hrem := block_omissions hk (N%L)
  omega

end ShortIntervals
