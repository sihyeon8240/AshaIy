module

public import Mathlib.Order.Bounds.Basic

import Mathlib.Data.Nat.Find

public section

namespace MathematicalAnalysis.TheRealAndComplexNumberSystems

open Set

/-- Proposition: zero is not a successor and the successor map is injective. -/
theorem successor_laws : (∀ n : ℕ, Nat.succ n ≠ 0) ∧ Function.Injective Nat.succ :=
  ⟨Nat.succ_ne_zero, fun _ _ => Nat.succ.inj⟩

/-- Definition: an inductive set contains zero and is closed under successors. -/
@[expose]
def IsInductive (S : Set ℕ) : Prop :=
  0 ∈ S ∧ ∀ n ∈ S, n + 1 ∈ S

/-- Theorem: an inductive set contains every natural number. -/
theorem eq_univ_of_inductive (S : Set ℕ) (h : IsInductive S) : S = univ := by
  obtain ⟨h0, hs⟩ := h

  apply eq_univ_of_forall
  intro n

  induction n with
  | zero => exact h0
  | succ n ih => exact hs n ih

/-- Theorem: every nonempty set of natural numbers has a least element. -/
theorem exists_least_nat (S : Set ℕ) (hS : S.Nonempty) : ∃ n, IsLeast S n := by
  classical

  exact ⟨Nat.find hS, Nat.find_spec hS, fun _ hn => Nat.find_min' hS hn⟩

variable {X : Type*} [LinearOrder X]

/-- Proposition: strict comparison in a linear order is trichotomous and transitive. -/
theorem linear_order_laws (x y z : X) :
    (x < y ∨ x = y ∨ y < x) ∧ (x < y → y < z → x < z) :=
  ⟨lt_trichotomy x y, lt_trans⟩

/-- Definition: boundedness above and below in terms of comparisons. -/
theorem bounds_iff (S : Set X) :
    (BddAbove S ↔ ∃ a, ∀ x ∈ S, x ≤ a) ∧
      (BddBelow S ↔ ∃ a, ∀ x ∈ S, a ≤ x) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- Definition: every nonempty set bounded above has a supremum. -/
@[expose]
def HasLeastUpperBoundProperty (X : Type*) [LinearOrder X] : Prop :=
  ∀ S : Set X, S.Nonempty → BddAbove S → ∃ a, IsLUB S a

/-- Proposition: a supremum is an upper bound approached from below. -/
theorem isLUB_iff (S : Set X) (a : X) :
    IsLUB S a ↔ a ∈ upperBounds S ∧ ∀ b < a, ∃ x ∈ S, b < x := by
  constructor

  · intro h
    refine ⟨h.1, ?_⟩
    intro b hb
    by_contra hn

    have hbound : b ∈ upperBounds S := by
      intro x hx
      exact le_of_not_gt (fun hbx => hn ⟨x, hx, hbx⟩)

    exact hb.not_ge (h.2 hbound)

  · rintro ⟨ha, h⟩
    refine ⟨ha, ?_⟩
    intro b hb
    by_contra! hba

    obtain ⟨x, hx, hbx⟩ := h b hba
    exact hbx.not_ge (hb hx)

/-- Proposition: an infimum is a lower bound approached from above. -/
theorem isGLB_iff (S : Set X) (a : X) :
    IsGLB S a ↔ a ∈ lowerBounds S ∧ ∀ b > a, ∃ x ∈ S, x < b :=
  isLUB_iff (X := Xᵒᵈ) S a

/-- Theorem: the supremum of the lower bounds is the infimum. -/
theorem isGLB_of_isLUB_lowerBounds (S : Set X) (a : X) (h : IsLUB (lowerBounds S) a) :
    IsGLB S a := by
  refine ⟨?_, h.1⟩
  intro x hx
  exact h.2 (fun _ hb => hb hx)

/-- Theorem: the least-upper-bound property implies the greatest-lower-bound property. -/
theorem exists_isGLB (h : HasLeastUpperBoundProperty X) (S : Set X) (hne : S.Nonempty)
    (hb : BddBelow S) : ∃ a, IsGLB S a := by
  obtain ⟨x, hx⟩ := hne
  have hub : BddAbove (lowerBounds S) := ⟨x, fun _ hy => hy hx⟩

  obtain ⟨a, ha⟩ := h (lowerBounds S) hb hub
  exact ⟨a, isGLB_of_isLUB_lowerBounds S a ha⟩

end MathematicalAnalysis.TheRealAndComplexNumberSystems
