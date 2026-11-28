import ForcedPins
import Reflection

namespace CenterCover

def core : Finset ℕ := CubePins.boundary ∪ ([103,110] : List ℕ).toFinset
def middle : Finset ℕ := Finset.Icc 104 109
def Upper (P : Finset ℕ) (bound : ℕ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 212 → (A : Set ℕ).IsAPOfLengthFree 3 →
    P ⊆ A → A.card ≤ bound

private theorem mirror {x y b : ℕ}
    (hp : insert x core ⊆ Finset.Icc 1 212)
    (he : CubeReflection.reflect (insert x core)=insert y core)
    (h : Upper (insert x core) b) : Upper (insert y core) b := by
  intro A hA hf hin
  apply CubeReflection.transfer hA hf (P:=insert x core) _ hp h
  rwa [he]

/-- A 43-point bound in these four subfamilies implies the same bound for
every center pattern containing both 103 and 110, without enumerating cubes. -/
theorem combine {b : ℕ}
    (emptyMiddle : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 212 → (A : Set ℕ).IsAPOfLengthFree 3 →
      core ⊆ A → Disjoint A middle → A.card ≤ b)
    (with104 : Upper (insert 104 core) b) (with105 : Upper (insert 105 core) b)
    (with106 : Upper (insert 106 core) b) : Upper core b := by
  intro A hA hf hcore
  by_cases h : Disjoint A middle
  · exact emptyMiddle A hA hf hcore h
  obtain ⟨x,hx,hmid⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hmid
  have use (i : ℕ) (hi : i ∈ A) (h : Upper (insert i core) b) : A.card ≤ b :=
    h A hA hf (Finset.insert_subset hi hcore)
  revert hx
  interval_cases x
  · intro hx; exact use _ hx with104
  · intro hx; exact use _ hx with105
  · intro hx; exact use _ hx with106
  · intro hx; exact use _ hx (mirror (by decide) (by decide) with106)
  · intro hx; exact use _ hx (mirror (by decide) (by decide) with105)
  · intro hx; exact use _ hx (mirror (by decide) (by decide) with104)

end CenterCover
