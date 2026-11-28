import Mathlib.Data.Nat.Basic

namespace Totalizer

/-- The forward and reverse DIMACS clauses for merging two arrays of threshold bits.
A threshold at index i (one-based) means at least i groups are occupied. -/
structure Merge (nl nr width : ℕ) (left right parent : ℕ → Prop) : Prop where
  forward : ∀ i ≤ nl, ∀ j ≤ nr, 0 < i+j → i+j ≤ width →
    (i=0 ∨ left i) → (j=0 ∨ right j) → parent (i+j)
  reverse : ∀ i ≤ nl, ∀ j ≤ nr, i+j < width → parent (i+j+1) →
    (i<nl ∧ left (i+1)) ∨ (j<nr ∧ right (j+1))

/-- A merge forces every output bit, including when the totalizer is truncated. -/
theorem merge_correct {nl nr width a b : ℕ} {left right parent : ℕ → Prop}
    (ha : a ≤ nl) (hb : b ≤ nr) (hw : width ≤ nl+nr)
    (hl : ∀ i, 0 < i → i ≤ nl → (left i ↔ i ≤ a))
    (hr : ∀ j, 0 < j → j ≤ nr → (right j ↔ j ≤ b))
    (h : Merge nl nr width left right parent) {t : ℕ} (ht : 0 < t) (hle : t ≤ width) :
    parent t ↔ t ≤ a+b := by
  constructor
  · intro hp
    by_contra hbig
    let i := min nl (t-1-b)
    let j := t-1-i
    have hi : i ≤ nl := min_le_left _ _
    have hj : j ≤ nr := by dsimp [i,j];omega
    have hsum : i+j+1=t := by dsimp [i,j];omega
    have hia : a ≤ i := by dsimp [i];omega
    have hjb : b ≤ j := by dsimp [j,i];omega
    have bad := h.reverse i hi j hj (by omega) (hsum ▸ hp)
    rcases bad with ⟨hsize,hbit⟩|⟨hsize,hbit⟩
    · have := (hl _ (by omega) (by omega)).mp hbit; omega
    · have := (hr _ (by omega) (by omega)).mp hbit; omega
  · intro htotal
    let i := min a t
    let j := t-i
    have hi : i ≤ a := min_le_left _ _
    have hj : j ≤ b := by dsimp [i,j];omega
    have hsum : i+j=t := by dsimp [i,j];omega
    have hli : i=0 ∨ left i := by
      by_cases hz : i=0
      · exact Or.inl hz
      · exact Or.inr ((hl i (by omega) (by omega)).mpr hi)
    have hrj : j=0 ∨ right j := by
      by_cases hz : j=0
      · exact Or.inl hz
      · exact Or.inr ((hr j (by omega) (by omega)).mpr hj)
    exact hsum ▸ h.forward i (by omega) j (by omega) (by omega) (by omega) hli hrj

/-- The actual threshold values always satisfy the generated merge clauses. -/
theorem thresholds_model (nl nr width a b : ℕ) (ha : a ≤ nl) (hb : b ≤ nr) :
    Merge nl nr width (· ≤ a) (· ≤ b) (· ≤ a+b) := by
  constructor
  · intro i hi j hj hpos hcap hl hr; omega
  · intro i hi j hj hcap hp; omega

inductive Tree
  | leaf (occupied : Bool)
  | join (left right : Tree)

def Tree.count : Tree → ℕ
  | .leaf occupied => if occupied then 1 else 0
  | .join left right => left.count+right.count

def Tree.groups : Tree → ℕ
  | .leaf _ => 1
  | .join left right => left.groups+right.groups

def Tree.width (t : Tree) (limit : ℕ) : ℕ := min limit t.groups

theorem Tree.count_le_groups (t : Tree) : t.count ≤ t.groups := by
  induction t with
  | leaf occupied => cases occupied <;> decide
  | join l r hl hr => exact Nat.add_le_add hl hr

/-- A valuation satisfying all clauses of a totalizer with the given occupied leaves. -/
inductive Satisfies (limit : ℕ) : Tree → (ℕ → Prop) → Prop where
  | leaf (b : Bool) (out : ℕ → Prop) (h : out 1 ↔ b=true) : Satisfies limit (.leaf b) out
  | join {l r : Tree} {left right parent : ℕ → Prop}
      (hl : Satisfies limit l left) (hr : Satisfies limit r right)
      (hm : Merge (l.width limit) (r.width limit) ((Tree.join l r).width limit) left right parent) :
      Satisfies limit (.join l r) parent

theorem sound {limit : ℕ} {t : Tree} {out : ℕ → Prop}
    (h : Satisfies limit t out) (i : ℕ) (hi : 0 < i) (hw : i ≤ t.width limit) :
    out i ↔ i ≤ t.count := by
  induction h generalizing i with
  | leaf b out h =>
    simp only [Tree.width,Tree.groups] at hw
    have he : i=1 := by omega
    subst i
    cases b <;> simpa [Tree.count] using h
  | @join l r left right parent hl hr hm ihl ihr =>
    let a := min limit l.count
    let b := min limit r.count
    have hcl := l.count_le_groups
    have hcr := r.count_le_groups
    have ha : a ≤ l.width limit := by dsimp [a,Tree.width];omega
    have hb : b ≤ r.width limit := by dsimp [b,Tree.width];omega
    have hwidth : (l.join r).width limit ≤ l.width limit+r.width limit := by
      simp only [Tree.width, Tree.groups];omega
    have hh := merge_correct ha hb hwidth
      (fun j hj hlen => (ihl j hj hlen).trans (by dsimp [a,Tree.width] at *;omega))
      (fun j hj hlen => (ihr j hj hlen).trans (by dsimp [b,Tree.width] at *;omega)) hm hi hw
    apply hh.trans
    simp only [Tree.width,Tree.groups] at hw
    dsimp [Tree.count,a,b]
    omega

/-- Occupied leaves always extend to a satisfying valuation by assigning each
internal output its exact subtree threshold. This is the direction needed when
using an UNSAT certificate to rule out a combinatorial candidate. -/
theorem canonical_model (limit : ℕ) (t : Tree) :
    Satisfies limit t (fun i => i ≤ t.count) := by
  induction t with
  | leaf b =>
    apply Satisfies.leaf
    cases b <;> decide
  | join l r hl hr =>
    apply Satisfies.join hl hr
    constructor
    · intro i hi j hj hp hw hi' hj'
      change i+j ≤ l.count+r.count
      omega
    · intro i hi j hj hw hp
      change i+j+1 ≤ l.count+r.count at hp
      have hcl := l.count_le_groups
      have hcr := r.count_le_groups
      simp only [Tree.width,Tree.groups] at hi hj hw ⊢
      omega

end Totalizer
