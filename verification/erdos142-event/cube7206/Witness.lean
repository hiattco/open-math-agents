import ShortIntervals

namespace Cube7206

/-- A finite midpoint test implies the project's progression-free predicate. -/
theorem free_of_midpoints {S : Finset ℕ}
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → 2*y-x ∉ S) :
    (S : Set ℕ).IsAPOfLengthFree 3 := by
  apply (ShortIntervals.apFree_iff (by decide : 1 < 3)).mpr
  rintro ⟨a,d,hd,ha⟩
  have h0 : a ∈ S := by simpa using ha 0 (by decide)
  have h1 : a+d ∈ S := by simpa using ha 1 (by decide)
  have h2 : a+2*d ∈ S := by simpa using ha 2 (by decide)
  exact h a h0 (a+d) h1 (by omega) (by rwa [show 2*(a+d)-a = a+2*d by omega])

def witness : Finset ℕ := ([1, 3, 7, 9, 22, 24, 34, 38, 40, 50, 63, 64, 68, 70, 81, 82, 85, 103, 105, 108, 110, 145, 151, 154, 162, 164, 165, 171, 175, 181, 189, 190, 193, 195, 204, 206, 210, 212] : List ℕ).toFinset
def required : Finset ℕ := ([1, 3, 7, 9, 103, 105, 108, 110, 204, 206, 210, 212] : List ℕ).toFinset
def excluded : Finset ℕ := ([2, 4, 5, 6, 8, 104, 106, 107, 109, 205, 207, 208, 209, 211] : List ℕ).toFinset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem witness_properties :
    witness.card = 38 ∧ witness ⊆ Finset.Icc 1 212 ∧
    required ⊆ witness ∧ Disjoint excluded witness ∧
    (witness : Set ℕ).IsAPOfLengthFree 3 := by
  refine ⟨by decide, by decide, by decide, by decide, free_of_midpoints ?_⟩
  decide

end Cube7206
