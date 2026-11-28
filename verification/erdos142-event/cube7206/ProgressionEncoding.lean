import CliqueCertificates

namespace ProgressionEncoding

open CliqueCertificates Finset

theorem triple_swap {x y z : ℕ} : Triple x y z → Triple y x z := by
  unfold Triple; omega

theorem triple_rotate {x y z : ℕ} : Triple x y z → Triple z x y := by
  unfold Triple; omega

theorem free_iff_no_triple {A : Finset ℕ} :
    (A : Set ℕ).IsAPOfLengthFree 3 ↔
    ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ¬ Triple x y z := by
  constructor
  · intro hf x hx y hy z hz ht
    exact no_conflict hf (Finset.Subset.refl A) hx hy ⟨z,hz,ht⟩
  · intro h
    apply (ShortIntervals.apFree_iff (by decide : 1 < 3)).mpr
    rintro ⟨a,d,hd,ha⟩
    have h0 : a ∈ A := by simpa using ha 0 (by decide)
    have h1 : a+d ∈ A := by simpa using ha 1 (by decide)
    have h2 : a+2*d ∈ A := by simpa using ha 2 (by decide)
    exact h a h0 (a+d) h1 (a+2*d) h2 (by unfold Triple;omega)

/-- Unit exclusions, binary conflict clauses and free-set triple clauses collectively
enforce the original progression predicate with a fixed set P of required points. -/
theorem union_free_iff {P U : Finset ℕ} :
    ((P ∪ U : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 ↔
      (P : Set ℕ).IsAPOfLengthFree 3 ∧ (U : Set ℕ).IsAPOfLengthFree 3 ∧
      (∀ x ∈ U, ∀ y ∈ P, ¬ Conflict P x y) ∧
      (∀ x ∈ U, ∀ y ∈ U, ¬ Conflict P x y) := by
  constructor
  · intro hf
    have hP : P ⊆ P ∪ U := subset_union_left
    have hU : U ⊆ P ∪ U := subset_union_right
    exact ⟨fun T hT hAP => hf T (hT.trans hP) hAP,fun T hT hAP => hf T (hT.trans hU) hAP,
      fun _ hx _ hy => no_conflict hf hP (hU hx) (hP hy),
      fun _ hx _ hy => no_conflict hf hP (hU hx) (hU hy)⟩
  · rintro ⟨hP,hU,hunit,hpair⟩
    apply free_iff_no_triple.mpr
    intro x hx y hy z hz ht
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy <;>
      rcases mem_union.mp hz with hz|hz
    · exact free_iff_no_triple.mp hP _ hx _ hy _ hz ht
    · exact hunit _ hz _ hx ⟨y,hy,triple_rotate ht⟩
    · exact hunit _ hy _ hx ⟨z,hz,triple_swap ht⟩
    · exact hpair _ hy _ hz ⟨x,hx,triple_rotate (triple_rotate ht)⟩
    · exact hunit _ hx _ hy ⟨z,hz,ht⟩
    · exact hpair _ hz _ hx ⟨y,hy,triple_rotate ht⟩
    · exact hpair _ hx _ hy ⟨z,hz,ht⟩
    · exact free_iff_no_triple.mp hU _ hx _ hy _ hz ht

/-- Each occupied clique contributes exactly one selected point. -/
theorem count_occupied {P U : Finset ℕ} (C : Finset (Finset ℕ))
    (cover : U ⊆ C.biUnion id) (disjoint : (C : Set (Finset ℕ)).PairwiseDisjoint id)
    (cliques : ∀ c ∈ C, ∀ x ∈ c, ∀ y ∈ c, x ≠ y → Conflict P x y)
    (pairs : ∀ x ∈ U, ∀ y ∈ U, ¬ Conflict P x y) :
    U.card = (C.filter (fun c => (c ∩ U).Nonempty)).card := by
  classical
  have he : U = C.biUnion (fun c => c ∩ U) := by
    ext x
    constructor
    · intro hx
      obtain ⟨c,hc,hm⟩ := mem_biUnion.mp (cover hx)
      exact mem_biUnion.mpr ⟨c,hc,mem_inter.mpr ⟨hm,hx⟩⟩
    · intro hx
      obtain ⟨c,_,hm⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hm).2
  have hd : (C : Set (Finset ℕ)).PairwiseDisjoint (fun c => c ∩ U) := by
    intro c hc d hd hn
    exact (disjoint hc hd hn).mono (inter_subset_left) (inter_subset_left)
  calc
    U.card = (C.biUnion (fun c => c ∩ U)).card := congrArg Finset.card he
    _ = ∑ c ∈ C, (c ∩ U).card := card_biUnion hd
    _ = _ := by
      rw [card_filter]
      apply sum_congr rfl
      intro c hc
      have h1 : (c ∩ U).card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        by_contra hn
        exact pairs x (mem_inter.mp hx).2 y (mem_inter.mp hy).2
          (cliques c hc x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 hn)
      split_ifs with h
      · have := card_pos.mpr h; omega
      · have : (c ∩ U).card = 0 := by
          by_contra hn; exact h (card_pos.mp (by omega))
        exact this

end ProgressionEncoding
