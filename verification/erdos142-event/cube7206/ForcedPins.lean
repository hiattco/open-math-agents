import CliqueCertificates

namespace CubePins

open CliqueCertificates

def boundary : Finset ℕ := ([1,3,7,9,204,206,210,212] : List ℕ).toFinset
def boundaryExclusions : Finset ℕ := ([2,4,5,6,8,205,207,208,209,211] : List ℕ).toFinset
def central : Finset ℕ := ([103,105,108,110] : List ℕ).toFinset
def centralExclusions : Finset ℕ := ([104,106,107,109] : List ℕ).toFinset

/-- A negative membership requirement follows from two positive requirements. -/
theorem disjoint_of_witnesses {P E A : Finset ℕ}
    (certificate : ∀ x ∈ E, ∃ y ∈ P, ∃ z ∈ P, Triple x y z)
    (hf : (A : Set ℕ).IsAPOfLengthFree 3) (hp : P ⊆ A) : Disjoint A E := by
  apply Finset.disjoint_left.mpr
  intro x hx he
  obtain ⟨y,hy,z,hz,htriple⟩ := certificate x he
  exact no_conflict hf hp hx (hp hy) ⟨z,hz,htriple⟩

theorem boundary_forces_exclusions {A : Finset ℕ}
    (hf : (A : Set ℕ).IsAPOfLengthFree 3) (h : boundary ⊆ A) :
    Disjoint A boundaryExclusions := by
  apply disjoint_of_witnesses (P := boundary) _ hf h
  unfold Triple
  decide

theorem center_forces_exclusions {A : Finset ℕ}
    (hf : (A : Set ℕ).IsAPOfLengthFree 3) (h : central ⊆ A) :
    Disjoint A centralExclusions := by
  apply disjoint_of_witnesses (P := central) _ hf h
  unfold Triple
  decide

/-- To apply the cube-7206 check, it suffices to test the twelve positive pins. -/
theorem cube7206_positive_only {A : Finset ℕ} (hf : (A : Set ℕ).IsAPOfLengthFree 3) :
    boundary ∪ central ⊆ A ↔
    boundary ∪ central ⊆ A ∧ Disjoint A (boundaryExclusions ∪ centralExclusions) := by
  refine ⟨fun h => ⟨h,?_⟩, And.left⟩
  exact Finset.disjoint_union_right.mpr
    ⟨boundary_forces_exclusions hf (Finset.union_subset_iff.mp h).1,
     center_forces_exclusions hf (Finset.union_subset_iff.mp h).2⟩

end CubePins
