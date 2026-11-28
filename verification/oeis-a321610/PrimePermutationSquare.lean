import Mathlib.Algebra.Group.End
import Mathlib.Logic.Equiv.Sum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Basic

/-!
# Square counts and the exceptional zero in OEIS A321610

Zhi-Wei Sun asked about the prime-sum permutations. Max Alekseyev recorded the
perfect-matching proof of squarehood at https://oeis.org/A321610 in 2025.
This standalone Lean formalization follows that argument. The last lemma
certifies the exceptional zero by checking two rows of the n = 7 graph.
Formalization: @hiattco, Left to Solve.
-/

namespace PermutationMatchingSquare

variable {α β : Type*} (R : α → β → Prop)

/-- A perfect matching in a bipartite graph, written in the left-to-right direction. -/
def Matching := {e : α ≃ β // ∀ a, R a (e a)}

/-- A permutation whose arrows are all edges of the same undirected bipartite graph. -/
def Admissible := {p : Equiv.Perm (α ⊕ β) //
  (∀ a, ∃ b, p (.inl a) = .inr b ∧ R a b) ∧
  (∀ b, ∃ a, p (.inr b) = .inl a ∧ R a b)}

def assemble (pair : Matching R × Matching R) : Admissible R := by
  rcases pair with ⟨⟨f,hf⟩,⟨g,hg⟩⟩
  refine ⟨(Equiv.sumCongr f g.symm).trans (Equiv.sumComm _ _),?_,?_⟩
  · intro a
    exact ⟨f a,rfl,hf a⟩
  · intro b
    exact ⟨g.symm b,rfl,by simpa using hg (g.symm b)⟩

theorem assemble_injective : Function.Injective (assemble R) := by
  rintro ⟨⟨f,hf⟩,⟨g,hg⟩⟩ ⟨⟨f',hf'⟩,⟨g',hg'⟩⟩ h
  have H := congrArg Subtype.val h
  have h₁ : f = f' := by
    ext a
    exact Sum.inr.inj (Equiv.congr_fun H (.inl a))
  have h₂ : g.symm = g'.symm := by
    ext b
    exact Sum.inl.inj (Equiv.congr_fun H (.inr b))
  have h₃ := congrArg Equiv.symm h₂
  exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₃)

theorem assemble_surjective : Function.Surjective (assemble R) := by
  rintro ⟨p, hp, hq⟩
  let f (a : α) : β := (hp a).choose
  let g (b : β) : α := (hq b).choose
  have ef (a : α) : p (.inl a) = .inr (f a) := (hp a).choose_spec.1
  have eg (b : β) : p (.inr b) = .inl (g b) := (hq b).choose_spec.1
  have bijf : Function.Bijective f := by
    constructor
    · intro a a' h
      exact Sum.inl.inj (p.injective ((ef a).trans ((congrArg Sum.inr h).trans (ef a').symm)))
    · intro b
      obtain ⟨a | b', h⟩ := p.surjective (.inr b)
      · exact ⟨a, Sum.inr.inj ((ef a).symm.trans h)⟩
      · rw [eg b'] at h
        cases h
  have bijg : Function.Bijective g := by
    constructor
    · intro b b' h
      exact Sum.inr.inj (p.injective ((eg b).trans ((congrArg Sum.inl h).trans (eg b').symm)))
    · intro a
      obtain ⟨a' | b, h⟩ := p.surjective (.inl a)
      · rw [ef a'] at h
        cases h
      · exact ⟨b, Sum.inl.inj ((eg b).symm.trans h)⟩
  let F := Equiv.ofBijective f bijf
  let G := Equiv.ofBijective g bijg
  have hr (a : α) : R a (G.symm a) := by
    have h := (hq (G.symm a)).choose_spec.2
    change R (G (G.symm a)) (G.symm a) at h
    simpa using h
  refine ⟨⟨⟨F,fun a => (hp a).choose_spec.2⟩, ⟨G.symm,hr⟩⟩,?_⟩
  apply Subtype.ext
  apply Equiv.ext
  rintro (a | b)
  · exact (ef a).symm
  · exact (eg b).symm

noncomputable def pairing : Admissible R ≃ (Matching R × Matching R) :=
  (Equiv.ofBijective (assemble R) ⟨assemble_injective R,assemble_surjective R⟩).symm

theorem square_count :
    Nat.card (Admissible R) = Nat.card (Matching R) * Nat.card (Matching R) :=
  (Nat.card_congr (pairing R)).trans (Nat.card_prod _ _)


section Loop
variable (c : α)

def WithLoop := {p : Equiv.Perm (α ⊕ β) //
  (∀ a, (∃ b, p (.inl a) = .inr b ∧ R a b) ∨ (a = c ∧ p (.inl a) = .inl c)) ∧
  (∀ b, ∃ a, p (.inr b) = .inl a ∧ R a b)}

def awayEquiv : ({a : α // a ≠ c} ⊕ β) ≃ {x : α ⊕ β // x ≠ .inl c} where
  toFun
    | .inl a => ⟨.inl a.val,fun h => a.property (Sum.inl.inj h)⟩
    | .inr b => ⟨.inr b,by simp⟩
  invFun
    | ⟨.inl a,ha⟩ => .inl ⟨a,fun h => ha (congrArg Sum.inl h)⟩
    | ⟨.inr b,_⟩ => .inr b
  left_inv := by rintro (a | b) <;> rfl
  right_inv := by rintro ⟨a | b,h⟩ <;> rfl

variable {R c}

private theorem nofix_to_admissible (p : WithLoop R c)
    (h : p.val (.inl c) ≠ .inl c) : ∃ q : Admissible R, q.val = p.val := by
  refine ⟨⟨p.val,?_,p.property.2⟩,rfl⟩
  intro a
  rcases p.property.1 a with good | ⟨rfl,bad⟩
  · exact good
  · exact (h bad).elim

private def restrict_p (p : WithLoop R c) (hf : p.val (.inl c) = .inl c) :
    Equiv.Perm ({a : α // a ≠ c} ⊕ β) :=
  let e := awayEquiv (β := β) c
  let f := p.val.subtypePerm (p := (· ≠ Sum.inl c))
    (fun _ => ⟨fun hn hx => hn ((congrArg p.val hx).trans hf),
      fun hn hx => hn (p.val.injective (hx.trans hf.symm))⟩)
  (e.trans f).trans e.symm

private theorem restrict_at (p : WithLoop R c) (hf : p.val (.inl c) = .inl c)
    (x : {a : α // a ≠ c} ⊕ β) :
    ((awayEquiv c) (restrict_p p hf x)).val = p.val ((awayEquiv c) x).val := by
  simp only [restrict_p, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

private def restrict_loop (p : WithLoop R c) (hf : p.val (.inl c) = .inl c) :
    Admissible (fun a : {a : α // a ≠ c} => R a.val) := by
  let e := awayEquiv (β := β) c
  let q := restrict_p p hf
  have eval_q (x) : (e (q x)).val = p.val (e x).val := by
    simp only [q, restrict_p, e, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  refine ⟨q,?_,?_⟩
  · intro a
    rcases p.property.1 a.val with ⟨b,hb,hr⟩ | ⟨ha,_⟩
    · refine ⟨b,?_,hr⟩
      apply e.injective
      apply Subtype.ext
      exact (eval_q (.inl a)).trans hb
    · exact (a.property ha).elim
  · intro b
    obtain ⟨a,ha,hr⟩ := p.property.2 b
    have hne : a ≠ c := by
      rintro rfl
      have := p.val.injective (ha.trans hf.symm)
      cases this
    refine ⟨⟨a,hne⟩,?_,hr⟩
    apply e.injective
    apply Subtype.ext
    exact (eval_q (.inr b)).trans ha

private noncomputable def extend_perm (q : Equiv.Perm ({a : α // a ≠ c} ⊕ β)) :
    Equiv.Perm (α ⊕ β) := by
  classical
  let e := awayEquiv (β := β) c
  exact Equiv.Perm.ofSubtype ((e.symm.trans q).trans e)

private theorem extend_at (q : Equiv.Perm ({a : α // a ≠ c} ⊕ β)) (x) :
    extend_perm q ((awayEquiv c x).val) = (awayEquiv c (q x)).val := by
  classical
  unfold extend_perm
  dsimp only
  rw [Equiv.Perm.ofSubtype_apply_of_mem (p := (· ≠ (Sum.inl c : α ⊕ β)))
    (a := (awayEquiv c x).val) _ (awayEquiv c x).property]
  simp only [Equiv.trans_apply, Subtype.coe_eta, Equiv.symm_apply_apply]

private theorem extend_at_loop (q : Equiv.Perm ({a : α // a ≠ c} ⊕ β)) :
    extend_perm q (.inl c) = .inl c := by
  classical
  unfold extend_perm
  exact Equiv.Perm.ofSubtype_apply_of_not_mem _ (not_not.mpr rfl)

private noncomputable def extend_loop (q : Admissible (fun a : {a : α // a ≠ c} => R a.val)) :
    WithLoop R c := by
  refine ⟨extend_perm q.val,?_,?_⟩
  · intro a
    by_cases h : a = c
    · subst a
      exact Or.inr ⟨rfl,extend_at_loop _⟩
    · obtain ⟨b,hb,hr⟩ := q.property.1 ⟨a,h⟩
      exact Or.inl ⟨b, (extend_at q.val (.inl ⟨a,h⟩)).trans
        (congrArg (fun x => (awayEquiv c x).val) hb),hr⟩
  · intro b
    obtain ⟨a,ha,hr⟩ := q.property.2 b
    exact ⟨a.val,(extend_at q.val (.inr b)).trans
      (congrArg (fun x => (awayEquiv c x).val) ha),hr⟩

private def forget_noloop (p : Admissible R) : WithLoop R c :=
  ⟨p.val, fun a => Or.inl (p.property.1 a),p.property.2⟩

private theorem nofix (p : Admissible R) : p.val (.inl c) ≠ .inl c := by
  obtain ⟨b,h,_⟩ := p.property.1 c
  rw [h]
  simp

private theorem fix_implies_sizes [Finite α] [Finite β] (p : WithLoop R c)
    (hf : p.val (.inl c) = .inl c) : Nat.card {a : α // a ≠ c} = Nat.card β :=
  Nat.card_congr (((pairing _) (restrict_loop p hf)).1.val)

private theorem nofix_implies_sizes (p : WithLoop R c) (h : p.val (.inl c) ≠ .inl c) :
    Nat.card α = Nat.card β := by
  obtain ⟨q,_⟩ := nofix_to_admissible p h
  exact Nat.card_congr (((pairing _) q).1.val)

private theorem card_without_lt [Finite α] : Nat.card {a : α // a ≠ c} < Nat.card α := by
  classical
  let _ := Fintype.ofFinite α
  simpa only [Nat.card_eq_fintype_card] using
    (Fintype.card_subtype_lt (p := (· ≠ c)) (x := c) (by simp))

theorem balanced_moves [Finite α] [Finite β] (p : WithLoop R c)
    (sizes : Nat.card α = Nat.card β) : p.val (.inl c) ≠ .inl c := by
  intro hf
  have h := fix_implies_sizes p hf
  have hlt := card_without_lt (c := c)
  omega

theorem unbalanced_fixes (p : WithLoop R c) (sizes : Nat.card α ≠ Nat.card β) :
    p.val (.inl c) = .inl c := by
  by_contra h
  exact sizes (nofix_implies_sizes p h)

private theorem extend_injective : Function.Injective (extend_loop (R := R) (c := c)) := by
  intro q r h
  apply Subtype.ext
  apply Equiv.ext
  intro x
  apply (awayEquiv c).injective
  apply Subtype.ext
  have he := Equiv.congr_fun (congrArg Subtype.val h) ((awayEquiv c x).val)
  exact ((extend_at q.val x).symm.trans he).trans (extend_at r.val x)

private theorem extends_of_fix (p : WithLoop R c) (hf : p.val (.inl c) = .inl c) :
    extend_loop (restrict_loop p hf) = p := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  by_cases hx : x = .inl c
  · subst x
    exact (extend_at_loop _).trans hf.symm
  · let w : {z : α ⊕ β // z ≠ .inl c} := ⟨x,hx⟩
    obtain ⟨y, hy⟩ := (awayEquiv c).surjective w
    have hx' : (awayEquiv c y).val = x := congrArg Subtype.val hy
    rw [← hx']
    exact (extend_at _ y).trans (restrict_at p hf y)

theorem balanced_count [Finite α] [Finite β] (sizes : Nat.card α = Nat.card β) :
    Nat.card (WithLoop R c) = Nat.card (Matching R)*Nat.card (Matching R) := by
  have bij : Function.Bijective (forget_noloop (R := R) (c := c)) := by
    constructor
    · intro f g h
      exact Subtype.ext (congrArg (fun z : WithLoop R c => z.val) h)
    · intro p
      obtain ⟨q,hq⟩ := nofix_to_admissible p (balanced_moves p sizes)
      exact ⟨q,Subtype.ext hq⟩
  exact (Nat.card_congr (Equiv.ofBijective _ bij).symm).trans (square_count R)

theorem unbalanced_count (sizes : Nat.card α ≠ Nat.card β) :
    Nat.card (WithLoop R c) =
    Nat.card (Matching (fun a : {a : α // a ≠ c} => R a.val)) *
    Nat.card (Matching (fun a : {a : α // a ≠ c} => R a.val)) := by
  have bij : Function.Bijective (extend_loop (R := R) (c := c)) := by
    refine ⟨extend_injective,?_⟩
    intro p
    obtain hf := unbalanced_fixes p sizes
    exact ⟨_,extends_of_fix p hf⟩
  exact (Nat.card_congr (Equiv.ofBijective _ bij).symm).trans (square_count _)

theorem withLoop_square [Finite α] [Finite β] (R : α → β → Prop) (c : α) :
    ∃ k : ℕ, Nat.card (WithLoop R c) = k*k := by
  by_cases sizes : Nat.card α = Nat.card β
  · exact ⟨_,balanced_count sizes⟩
  · exact ⟨_,unbalanced_count sizes⟩


end Loop

end PermutationMatchingSquare

namespace PermutationParity

/-- Fin n represents labels 1,...,n, so an even index represents an odd label. -/
abbrev Left (n : ℕ) := {i : Fin n // i.val % 2 = 0}
abbrev Right (n : ℕ) := {i : Fin n // ¬ i.val % 2 = 0}

def partition (n : ℕ) : Left n ⊕ Right n ≃ Fin n :=
  Equiv.sumCompl (fun i : Fin n => i.val % 2 = 0)

def leftIndex (n : ℕ) : Left n ≃ Fin ((n + 1) / 2) where
  toFun := fun ⟨i, h⟩ => ⟨i.val / 2, by have := i.isLt; omega⟩
  invFun := fun i => ⟨⟨2 * i.val, by have := i.isLt; omega⟩, by dsimp; omega⟩
  left_inv := by
    rintro ⟨⟨i, hi⟩, h⟩
    apply Subtype.ext; apply Fin.ext
    change i % 2 = 0 at h
    change 2 * (i / 2) = i
    omega
  right_inv := by intro i; apply Fin.ext; dsimp; omega

def rightIndex (n : ℕ) : Right n ≃ Fin (n / 2) where
  toFun := fun ⟨i, h⟩ => ⟨i.val / 2, by have := i.isLt; omega⟩
  invFun := fun i => ⟨⟨2 * i.val + 1, by have := i.isLt; omega⟩, by dsimp; omega⟩
  left_inv := by
    rintro ⟨⟨i, hi⟩, h⟩
    apply Subtype.ext; apply Fin.ext
    change ¬ i % 2 = 0 at h
    change 2 * (i / 2) + 1 = i
    omega
  right_inv := by intro i; apply Fin.ext; dsimp; omega

theorem left_card (n : ℕ) : Nat.card (Left n) = (n + 1) / 2 :=
  (Nat.card_congr (leftIndex n)).trans (Nat.card_fin _)

theorem right_card (n : ℕ) : Nat.card (Right n) = n / 2 :=
  (Nat.card_congr (rightIndex n)).trans (Nat.card_fin _)

def first {n : ℕ} (hn : 0 < n) : Left n := ⟨⟨0, hn⟩, rfl⟩

/-- The only prime sum of two positive squares of the same parity is 1²+1². -/
theorem same_parity {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hpar : x % 2 = y % 2)
    (hp : Nat.Prime (x^2 + y^2)) : x = 1 ∧ y = 1 := by
  have hd : 2 ∣ x^2 + y^2 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, pow_two, pow_two, Nat.mul_mod, Nat.mul_mod y y, hpar]
    rcases (show y % 2 = 0 ∨ y % 2 = 1 by omega) with h | h <;> simp [h]
  have heq := (Nat.dvd_prime_two_le hp (show 2 ≤ 2 by decide)).mp hd
  rw [pow_two, pow_two] at heq
  have h₁ := Nat.le_mul_self x
  have h₂ := Nat.le_mul_self y
  omega

def good {n : ℕ} (i j : Fin n) : Prop :=
  Nat.Prime ((i.val + 1)^2 + (j.val + 1)^2)

theorem good_symm {n : ℕ} (i j : Fin n) : good i j ↔ good j i := by
  simp [good, Nat.add_comm]

theorem good_left_left {n : ℕ} (hn : 0 < n) (i j : Left n) :
    good i.val j.val ↔ i = first hn ∧ j = first hn := by
  constructor
  · intro h
    obtain ⟨hx, hy⟩ := same_parity (Nat.zero_lt_succ i.val.val) (Nat.zero_lt_succ j.val.val)
      (by have := i.property; have := j.property; omega) h
    constructor
    · apply Subtype.ext; apply Fin.ext; change i.val.val = 0; omega
    · apply Subtype.ext; apply Fin.ext; change j.val.val = 0; omega
  · rintro ⟨rfl, rfl⟩
    exact Nat.prime_two

theorem not_good_right_right {n : ℕ} (i j : Right n) : ¬ good i.val j.val := by
  intro h
  have hi := i.property
  have hj := j.property
  obtain ⟨hx, _⟩ := same_parity (Nat.zero_lt_succ i.val.val) (Nat.zero_lt_succ j.val.val)
    (by omega) h
  omega

end PermutationParity
-- Paste after PermutationMatchingSquare and PermutationParity.
namespace PermutationParity

open PermutationMatchingSquare

def cross {n : ℕ} (a : Left n) (b : Right n) : Prop := good a.val b.val

private theorem allowed_iff {n : ℕ} (hn : 0 < n) (p : Equiv.Perm (Left n ⊕ Right n)) :
    (∀ x, good (partition n x) (partition n (p x))) ↔
    (∀ a, (∃ b, p (.inl a) = .inr b ∧ cross a b) ∨
      (a = first hn ∧ p (.inl a) = .inl (first hn))) ∧
    (∀ b, ∃ a, p (.inr b) = .inl a ∧ cross a b) := by
  constructor
  · intro h
    constructor
    · intro a
      have ha := h (.inl a)
      cases he : p (.inl a) with
      | inl a' =>
        rw [he] at ha
        obtain ⟨h₁, h₂⟩ := (good_left_left hn a a').mp ha
        exact .inr ⟨h₁, congrArg Sum.inl h₂⟩
      | inr b =>
        rw [he] at ha
        exact .inl ⟨b, rfl, ha⟩
    · intro b
      have hb := h (.inr b)
      cases he : p (.inr b) with
      | inl a =>
        rw [he] at hb
        exact ⟨a, rfl, (good_symm b.val a.val).mp hb⟩
      | inr b' =>
        rw [he] at hb
        exact (not_good_right_right b b' hb).elim
  · rintro ⟨hl, hr⟩ (a | b)
    · rcases hl a with ⟨b, he, h⟩ | ⟨ha, he⟩
      · rw [he]
        exact h
      · rw [he]
        exact (good_left_left hn a (first hn)).mpr ⟨ha, rfl⟩
    · obtain ⟨a, he, h⟩ := hr b
      rw [he]
      exact (good_symm a.val b.val).mp h

/-- Conjugate a permutation along the disjoint union of its two parity classes. -/
def primePermutationEquiv {n : ℕ} (hn : 0 < n) :
    WithLoop (@cross n) (first hn) ≃ {p : Equiv.Perm (Fin n) // ∀ x, good x (p x)} := by
  apply (partition n).permCongr.subtypeEquiv
  intro p
  constructor
  · intro hp y
    obtain ⟨x, rfl⟩ := (partition n).surjective y
    simpa using ((allowed_iff hn p).mpr hp) x
  · intro hp
    apply (allowed_iff hn p).mp
    intro x
    simpa using hp (partition n x)

end PermutationParity

/-!
# Prime sums from permutations of the first n positive integers

Zhi-Wei Sun formulated two conjectures for OEIS A321610. The entry also records
Max Alekseyev's perfect-matching argument for the square-count assertion.
The index i : Fin n represents the positive integer i.val + 1.

Source: https://oeis.org/A321610
Credit: @hiattco
-/

namespace OMA.S_oeis_a321610

/-- The number of permutations for which every sum of two squares is prime. -/
noncomputable def primePermutationCount (n : ℕ) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin n) //
    ∀ i : Fin n, Nat.Prime ((i.val + 1)^2 + ((σ i).val + 1)^2)}

theorem verified_square (n : ℕ) (hn : 0 < n) : IsSquare (primePermutationCount n) := by
  obtain ⟨k, hk⟩ := PermutationMatchingSquare.withLoop_square (@PermutationParity.cross n)
    (PermutationParity.first hn)
  exact ⟨k, (Nat.card_congr (PermutationParity.primePermutationEquiv hn)).symm.trans hk⟩
theorem seven_count : primePermutationCount 7 = 0 := by
  unfold primePermutationCount
  apply @Nat.card_of_isEmpty _ ⟨?_⟩
  rintro ⟨σ, hs⟩
  have rowThree : ∀ j : Fin 7, Nat.Prime (3^2 + (j.val+1)^2) → j = 1 := by decide +kernel
  have rowSeven : ∀ j : Fin 7, Nat.Prime (7^2 + (j.val+1)^2) → j = 1 := by decide +kernel
  have h₁ := rowThree (σ 2) (hs 2)
  have h₂ := rowSeven (σ 6) (hs 6)
  exact (by decide : (2 : Fin 7) ≠ 6) (σ.injective (h₁.trans h₂.symm))

#print axioms verified_square
#print axioms seven_count
end OMA.S_oeis_a321610
