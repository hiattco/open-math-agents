import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ShortIntervals

local notation "r" => Set.IsAPOfLengthFree.maxCard

-- The progression and attainment lemmas come from @mucoucah in the project’s merged Erdős 142 R3, via lower.R2.H1.R1.H2.R1.
lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

theorem le_extremal {k N : ℕ} {S : Finset ℕ} (hs : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨T, hT, _, rfl⟩
    simpa using Finset.card_le_card hT
  · exact ⟨S, hs, hf, rfl⟩

theorem short_upper {k N : ℕ} (hk : 1 < k) (hkN : k ≤ N) : r k N < N := by
  obtain ⟨S, hS, hf, he⟩ := exists_maximizer hk N
  have hne : S ≠ Finset.Icc 1 N := by
    rintro rfl
    apply (apFree_iff hk).mp hf
    refine ⟨1,1,by decide,?_⟩
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_Icc, mul_one]
    omega
  rw [he]
  simpa using Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS,hne⟩)

theorem near_diagonal {k N : ℕ} (hk : 1 < k) (hl : k ≤ N) (hu : N ≤ 2*k-2) :
    r k N = N-1 := by
  let S := (Finset.Icc 1 N).erase k
  have hs : S ⊆ Finset.Icc 1 N := Finset.erase_subset _ _
  have hf : (S : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff hk).mpr
    rintro ⟨a,d,hd,h⟩
    have term (i : ℕ) (hi : i < k) := Finset.mem_erase.mp (h i hi)
    have ha := (Finset.mem_Icc.mp (term 0 (by omega)).2).1
    have hend := (Finset.mem_Icc.mp (term (k-1) (by omega)).2).2
    simp only [zero_mul,add_zero] at ha
    have hd1 : d = 1 := by
      by_contra! hne
      have hh := Nat.mul_le_mul_left (k-1) (show 2 ≤ d by omega)
      omega
    subst d
    simp only [mul_one] at hend
    have hh := (term (k-a) (by omega)).1
    simp only [mul_one] at hh
    omega
  have hlow := le_extremal hs hf
  have hcard : S.card = N-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega,hl⟩)]
    simp
  rw [hcard] at hlow
  have := short_upper hk hl
  omega

private theorem minus_two {N : ℕ} {S : Finset ℕ} (hs : S ⊆ Finset.Icc 1 N)
    {x y : ℕ} (hx : x ∈ Finset.Icc 1 N) (hy : y ∈ Finset.Icc 1 N)
    (hxy : x ≠ y) (hxs : x ∉ S) (hys : y ∉ S) : S.card + 2 ≤ N := by
  have hsub : insert x (insert y S) ⊆ Finset.Icc 1 N :=
    Finset.insert_subset hx (Finset.insert_subset hy hs)
  have hcard := Finset.card_le_card hsub
  simpa [Finset.card_insert_of_notMem, hxs,hys,hxy, Nat.add_assoc] using hcard

private theorem hole {k : ℕ} (hk : 1 < k) {S : Finset ℕ}
    (hf : (S : Set ℕ).IsAPOfLengthFree k) (a d : ℕ) (hd : 0 < d) :
    ∃ i < k, a + i*d ∉ S := by
  by_contra! h
  exact (apFree_iff hk).mp hf ⟨a,d,hd,h⟩

private theorem erase_two_lower {k N : ℕ} (hk : 3 ≤ k) (hN : k+1 ≤ N) (hu : N ≤ 2*k) :
    N-2 ≤ r k N := by
  let S := ((Finset.Icc 1 N).erase k).erase (k+1)
  have hf : (S : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff (by omega)).mpr
    rintro ⟨a,d,hd,h⟩
    have term (i : ℕ) (hi : i < k) : a+i*d ≠ k+1 ∧ a+i*d ≠ k ∧ a+i*d ∈ Finset.Icc 1 N := by
      simpa only [S,Finset.mem_coe,Finset.mem_erase] using h i hi
    have ha := (Finset.mem_Icc.mp (term 0 (by omega)).2.2).1
    simp only [zero_mul,add_zero] at ha
    have he := (Finset.mem_Icc.mp (term (k-1) (by omega)).2.2).2
    have hd2 : d ≤ 2 := by
      by_contra! hn
      have := Nat.mul_le_mul_left (k-1) (show 3 ≤ d by omega)
      omega
    rcases (show d=1 ∨ d=2 by omega) with rfl|rfl
    · simp only [mul_one] at he
      by_cases hh : a = k+1
      · exact (term 0 (by omega)).1 (by simpa)
      · have := (term (k-a) (by omega)).2.1
        omega
    · have hh := term ((k+1-a)/2) (by omega)
      omega
  have hlow := le_extremal ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hf
  have hw : k+1 ∈ (Finset.Icc 1 N).erase k := by simp; omega
  have hw' : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  simpa [S,Finset.card_erase_of_mem hw,Finset.card_erase_of_mem hw',Nat.sub_sub] using hlow

theorem twice_length {k : ℕ} (hk : 3 ≤ k) : r k (2*k) = 2*k-2 := by
  obtain ⟨S,hs,hf,he⟩ := exists_maximizer (by omega : 1 < k) (2*k)
  obtain ⟨i,hi,hx⟩ := hole (by omega) hf 1 1 (by decide)
  obtain ⟨j,hj,hy⟩ := hole (by omega) hf (k+1) 1 (by decide)
  have hu := minus_two hs (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) (by omega) hx hy
  have hl := erase_two_lower hk (by omega : k+1 ≤ 2*k) le_rfl
  omega

theorem twice_sub_one_even {k : ℕ} (hk : 3 ≤ k) (hev : k % 2 = 0) :
    r k (2*k-1) = 2*k-3 := by
  obtain ⟨S,hs,hf,he⟩ := exists_maximizer (by omega : 1 < k) (2*k-1)
  obtain ⟨i,hi,hx⟩ := hole (by omega) hf 1 1 (by decide)
  obtain ⟨j,hj,hy⟩ := hole (by omega) hf k 1 (by decide)
  obtain ⟨l,hl,hz⟩ := hole (by omega) hf 1 2 (by decide)
  have hu : S.card + 2 ≤ 2*k-1 := by
    by_cases hh : 1+i*1 = k+j*1
    · exact minus_two hs (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) (by omega) hx hz
    · exact minus_two hs (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) hh hx hy
  have hb := erase_two_lower hk (by omega : k+1 ≤ 2*k-1) (by omega)
  omega

theorem twice_sub_one_odd {k : ℕ} (hk : 3 ≤ k) (ho : k % 2 = 1) :
    r k (2*k-1) = 2*k-2 := by
  let S := (Finset.Icc 1 (2*k-1)).erase k
  have hf : (S : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff (by omega)).mpr
    rintro ⟨a,d,hd,h⟩
    have term (i : ℕ) (hi : i < k) := Finset.mem_erase.mp (h i hi)
    have hs := (Finset.mem_Icc.mp (term 0 (by omega)).2).1
    simp only [zero_mul,add_zero] at hs
    have he := (Finset.mem_Icc.mp (term (k-1) (by omega)).2).2
    have hd2 : d ≤ 2 := by
      by_contra! hn
      have := Nat.mul_le_mul_left (k-1) (show 3 ≤ d by omega)
      omega
    rcases (show d=1 ∨ d=2 by omega) with rfl|rfl
    · have := (term (k-a) (by omega)).1
      omega
    · have := (term (k/2) (by omega)).1
      omega
  have hb := le_extremal (Finset.erase_subset _ _) hf
  have hw : k ∈ Finset.Icc 1 (2*k-1) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hc : S.card = 2*k-2 := by simp [S,Finset.card_erase_of_mem hw]; omega
  have ht := short_upper (by omega : 1 < k) (by omega : k ≤ 2*k-1)
  change S.card ≤ _ at hb
  omega

private theorem two_disjoint_windows {k N : ℕ} (hk : 1 < k) (hn : 2*k ≤ N) :
    r k N + 2 ≤ N := by
  obtain ⟨S,hs,hf,he⟩ := exists_maximizer hk N
  obtain ⟨i,hi,hx⟩ := hole hk hf 1 1 (by decide)
  obtain ⟨j,hj,hy⟩ := hole hk hf (k+1) 1 (by decide)
  rw [he]
  exact minus_two hs (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) (by omega) hx hy

theorem pre_triple {k N : ℕ} (hk : 3 ≤ k) (hl : 2*k ≤ N) (hu : N ≤ 3*k-3) :
    r k N = N-2 := by
  let x := if k%2 = 1 then k else k-1
  let y := 2*k-2
  have hxy : k-1 ≤ x ∧ x ≤ k ∧ x%2=1 := by dsimp [x]; split <;> omega
  have hy : y = 2*k-2 := rfl
  let S := ((Finset.Icc 1 N).erase x).erase y
  have hf : (S : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff (by omega)).mpr
    rintro ⟨a,d,hd,h⟩
    have term (i : ℕ) (hi : i < k) : a+i*d ≠ y ∧ a+i*d ≠ x ∧ a+i*d ∈ Finset.Icc 1 N := by
      simpa only [S,Finset.mem_coe,Finset.mem_erase] using h i hi
    have ha := (Finset.mem_Icc.mp (term 0 (by omega)).2.2).1
    simp only [zero_mul,add_zero] at ha
    have he := (Finset.mem_Icc.mp (term (k-1) (by omega)).2.2).2
    have hd2 : d ≤ 2 := by
      by_contra! hn
      have := Nat.mul_le_mul_left (k-1) (show 3 ≤ d by omega)
      omega
    rcases (show d=1 ∨ d=2 by omega) with rfl|rfl
    · by_cases hax : a ≤ x
      · by_cases hgap : x < a+k
        · have := (term (x-a) (by omega)).2.1
          omega
        · omega
      · have := (term (y-a) (by omega)).1
        omega
    · by_cases hp : a%2=1
      · have := (term ((x-a)/2) (by omega)).2.1
        omega
      · have := (term ((y-a)/2) (by omega)).1
        omega
  have hlow := le_extremal ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hf
  have hw : y ∈ (Finset.Icc 1 N).erase x := by simp; omega
  have hw' : x ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hcard : S.card = N-2 := by simp [S,Finset.card_erase_of_mem hw,Finset.card_erase_of_mem hw',Nat.sub_sub]
  change S.card ≤ _ at hlow
  have := two_disjoint_windows (by omega : 1 < k) hl
  omega
end ShortIntervals
