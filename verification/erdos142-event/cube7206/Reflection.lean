import ProgressionEncoding

namespace CubeReflection

def reflect (A : Finset ℕ) : Finset ℕ := A.image (fun x => 213-x)

theorem interval {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 212) : reflect A ⊆ Finset.Icc 1 212 := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  have := Finset.mem_Icc.mp (hA ha)
  exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

theorem involution {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 212) : reflect (reflect A) = A := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    have := (Finset.mem_Icc.mp (hA hz)).2
    rwa [show 213-(213-z)=z by omega]
  · intro h
    have := (Finset.mem_Icc.mp (hA h)).2
    exact Finset.mem_image.mpr ⟨213-x,Finset.mem_image.mpr ⟨x,h,rfl⟩, by omega⟩

theorem card {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 212) : (reflect A).card = A.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy h
  have := (Finset.mem_Icc.mp (hA hx)).2
  have := (Finset.mem_Icc.mp (hA hy)).2
  change 213-x=213-y at h
  omega

theorem free {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 212)
    (hf : (A : Set ℕ).IsAPOfLengthFree 3) : (reflect A : Set ℕ).IsAPOfLengthFree 3 := by
  apply ProgressionEncoding.free_iff_no_triple.mpr
  intro x hx y hy z hz ht
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
  have := (Finset.mem_Icc.mp (hA ha)).2
  have := (Finset.mem_Icc.mp (hA hb)).2
  have := (Finset.mem_Icc.mp (hA hc)).2
  apply ProgressionEncoding.free_iff_no_triple.mp hf a ha b hb c hc
  change CliqueCertificates.Triple (213-a) (213-b) (213-c) at ht
  unfold CliqueCertificates.Triple at *
  omega

theorem transfer {P A : Finset ℕ} {b : ℕ} (hA : A ⊆ Finset.Icc 1 212)
    (hf : (A : Set ℕ).IsAPOfLengthFree 3) (hp : reflect P ⊆ A) (hP : P ⊆ Finset.Icc 1 212)
    (bound : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 212 → (S : Set ℕ).IsAPOfLengthFree 3 →
      P ⊆ S → S.card ≤ b) : A.card ≤ b := by
  rw [← card hA]
  apply bound (reflect A) (interval hA) (free hA hf)
  rw [← involution hP]
  exact Finset.image_subset_image hp

end CubeReflection
