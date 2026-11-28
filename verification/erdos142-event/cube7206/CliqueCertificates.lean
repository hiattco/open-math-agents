import ShortIntervals
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

namespace CliqueCertificates
open Finset

/-- The unordered triple x,y,z is a nontrivial three-term progression. -/
def Triple (x y z : ℕ) : Prop :=
  x ≠ y ∧ (x+y=2*z ∨ x+z=2*y ∨ y+z=2*x)

/-- Any two positions in a conflict pair complete an AP with a pinned point. -/
def Conflict (P : Finset ℕ) (x y : ℕ) : Prop := ∃ z ∈ P, Triple x y z

private theorem no_midpoint {A : Finset ℕ} (hf : (A : Set ℕ).IsAPOfLengthFree 3)
    {x y z : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hxy : x < y) (he : x+y=2*z) : False := by
  apply (ShortIntervals.apFree_iff (by decide : 1 < 3)).mp hf
  refine ⟨x,z-x,by omega,?_⟩
  intro i hi
  interval_cases i
  · simpa using hx
  · simpa [show x + (z-x) = z by omega] using hz
  · simpa [show x + 2*(z-x) = y by omega] using hy

theorem no_conflict {A P : Finset ℕ} (hf : (A : Set ℕ).IsAPOfLengthFree 3)
    (hp : P ⊆ A) {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) : ¬ Conflict P x y := by
  rintro ⟨z,hz,hxy,h|h|h⟩
  all_goals have hz' := hp hz
  · rcases lt_or_gt_of_ne hxy with hlt|hlt
    · exact no_midpoint hf hx hy hz' hlt h
    · exact no_midpoint hf hy hx hz' hlt (by omega)
  · rcases lt_or_gt_of_ne (show x ≠ z by omega) with hlt|hlt
    · exact no_midpoint hf hx hz' hy hlt h
    · exact no_midpoint hf hz' hx hy hlt (by omega)
  · rcases lt_or_gt_of_ne (show y ≠ z by omega) with hlt|hlt
    · exact no_midpoint hf hy hz' hx hlt h
    · exact no_midpoint hf hz' hy hx hlt (by omega)

/-- P consists of forced points and V contains all possible additional points. -/
def Bound (P V : Finset ℕ) (b : ℕ) : Prop :=
  ∀ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree 3 → P ⊆ A → A ⊆ P ∪ V → A.card ≤ b

theorem small_leaf {P V : Finset ℕ} {b : ℕ} (hc : P.card+V.card ≤ b) : Bound P V b := by
  intro A _ _ h
  exact (card_le_card h).trans ((card_union_le P V).trans hc)

/-- A color class covers at most one additional point. -/
theorem clique_leaf {P V : Finset ℕ} {b : ℕ} (C : Finset (Finset ℕ))
    (cover : V ⊆ C.biUnion id)
    (cliques : ∀ c ∈ C, ∀ x ∈ c, ∀ y ∈ c, x ≠ y → Conflict P x y)
    (hc : P.card+C.card ≤ b) : Bound P V b := by
  intro A hf hp hv
  let D := A \ P
  have hd : D ⊆ C.biUnion (fun c => c ∩ A) := by
    intro x hx
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
    obtain ⟨c,hc,hx'⟩ := mem_biUnion.mp (cover ((mem_union.mp (hv ha)).resolve_left hn))
    exact mem_biUnion.mpr ⟨c,hc,mem_inter.mpr ⟨hx',ha⟩⟩
  have hsing (c : Finset ℕ) (hc : c∈C) : (c ∩ A).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra hn
    exact no_conflict hf hp (mem_inter.mp hx).2 (mem_inter.mp hy).2
      (cliques c hc x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 hn)
  have hcount := (card_le_card hd).trans (card_biUnion_le.trans (sum_le_sum hsing))
  have hD : D.card = A.card-P.card := card_sdiff_of_subset hp
  have := card_le_card hp
  simp at hcount
  omega

/-- Exclude x or include x and discard everything it would forbid. -/
theorem split {P V : Finset ℕ} {x b : ℕ}
    (neg : Bound P (V.erase x) b)
    (W : Finset ℕ) (keep : ∀ y ∈ V, y ≠ x → ¬ Conflict P x y → y ∈ W)
    (pos : Bound (insert x P) W b) : Bound P V b := by
  intro A hf hp hv
  by_cases hx : x ∈ A
  · apply pos A hf (insert_subset hx hp)
    intro y hy
    rcases mem_union.mp (hv hy) with h|h
    · exact mem_union_left _ (mem_insert_of_mem h)
    · by_cases hyx : y=x
      · subst y; exact mem_union_left _ (mem_insert_self _ _)
      · exact mem_union_right _ (keep y h hyx (no_conflict hf hp hx hy))
  · apply neg A hf hp
    intro y hy
    rcases mem_union.mp (hv hy) with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_erase.mpr ⟨fun e => hx (e ▸ hy),h⟩)

end CliqueCertificates
