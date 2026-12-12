module

public import Textbooks.MathematicalAnalysis.Chapters.TheRealAndComplexNumberSystems.OrderedSets
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

namespace MathematicalAnalysis.TheRealAndComplexNumberSystems

open Set
open scoped Pointwise

/-- Axiom: the real field contains an ordered copy of the rationals. -/
theorem rational_embedding : ∃ f : ℚ →+* ℝ, StrictMono f :=
  ⟨Rat.castHom ℝ, Rat.cast_strictMono⟩

/-- Axiom: the real field has the least-upper-bound property. -/
theorem real_complete_order : HasLeastUpperBoundProperty ℝ :=
  fun _ hne hb => Real.exists_isLUB hne hb

/-- Lemma: the real supremum is characterized by its upper bounds. -/
theorem real_isLUB {S : Set ℝ} (hne : S.Nonempty) (hb : BddAbove S) :
    IsLUB S (sSup S) := by
  rw [Real.sSup_def, dite_eq_left ⟨hne, hb⟩]
  exact (real_complete_order S hne hb).choose_spec

/-- Theorem: negating a supremum gives the infimum of the reflected set. -/
theorem real_isGLB {S : Set ℝ} (hne : S.Nonempty) (hb : BddBelow S) :
    IsGLB S (sInf S) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨a, ha⟩ := hb
  have hneg : -x ∈ -S := by simpa using hx

  have hub : -a ∈ upperBounds (-S) := by
    intro y hy
    exact le_neg.mp (ha (show -y ∈ S from hy))

  have h := real_isLUB ⟨-x, hneg⟩ ⟨-a, hub⟩
  rw [Real.sInf_def]
  constructor

  · intro y hy
    exact neg_le.mp (h.1 (show -y ∈ -S by simpa using hy))

  · intro b hb
    apply le_neg.mpr
    apply h.2
    intro y hy
    exact le_neg.mp (hb (show -y ∈ S from hy))

/-- Lemma: every member lies below the supremum. -/
theorem member_le_sup {S : Set ℝ} {x : ℝ} (hb : BddAbove S) (hx : x ∈ S) :
    x ≤ sSup S :=
  (real_isLUB ⟨x, hx⟩ hb).1 hx

/-- Lemma: the supremum lies below every upper bound. -/
theorem sup_le_bound {S : Set ℝ} {a : ℝ} (hne : S.Nonempty)
    (ha : ∀ x ∈ S, x ≤ a) : sSup S ≤ a :=
  (real_isLUB hne ⟨a, fun _ hx => ha _ hx⟩).2 (fun _ hx => ha _ hx)

/-- Lemma: every member bounds the infimum from above. -/
theorem inf_le_member {S : Set ℝ} {x : ℝ} (hb : BddBelow S) (hx : x ∈ S) :
    sInf S ≤ x :=
  (real_isGLB ⟨x, hx⟩ hb).1 hx

/-- Lemma: every lower bound lies below the infimum. -/
theorem bound_le_inf {S : Set ℝ} {a : ℝ} (hne : S.Nonempty)
    (ha : ∀ x ∈ S, a ≤ x) : a ≤ sInf S :=
  (real_isGLB hne ⟨a, fun _ hx => ha _ hx⟩).2 (fun _ hx => ha _ hx)

/-- Lemma: some member exceeds each strict lower estimate of the supremum. -/
theorem exists_gt_of_lt_sup {S : Set ℝ} {a : ℝ} (hne : S.Nonempty) (hb : BddAbove S)
    (ha : a < sSup S) : ∃ x ∈ S, a < x :=
  ((isLUB_iff S _).mp (real_isLUB hne hb)).2 a ha

/-- Lemma: some member lies below each strict upper estimate of the infimum. -/
theorem exists_lt_of_inf_lt {S : Set ℝ} {a : ℝ} (hne : S.Nonempty) (hb : BddBelow S)
    (ha : sInf S < a) : ∃ x ∈ S, x < a :=
  ((isGLB_iff S _).mp (real_isGLB hne hb)).2 a ha

/-- Lemma: every real number is less than some natural number. -/
theorem exists_nat_above (x : ℝ) : ∃ n : ℕ, x < n := by
  by_contra! hx

  let S := range (fun n : ℕ => (n : ℝ))

  have hb : x ∈ upperBounds S := by
    rintro _ ⟨n, rfl⟩
    exact hx n

  obtain ⟨a, ha⟩ := real_complete_order S (range_nonempty _) ⟨x, hb⟩
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := ((isLUB_iff S a).mp ha).2 (a - 1) (by linarith)

  have hsucc := ha.1 (show ((n + 1 : ℕ) : ℝ) ∈ S from mem_range_self (n + 1))
  rw [Nat.cast_succ] at hsucc
  linarith

/-- Theorem: positive multiples of a positive real are unbounded. -/
theorem archimedean (a b : ℝ) (ha : 0 < a) : ∃ n : ℕ, b < n * a := by
  obtain ⟨n, hn⟩ := exists_nat_above (b / a)
  exact ⟨n, (div_lt_iff₀ ha).mp hn⟩

/-- Corollary: reciprocal positive integers are arbitrarily small. -/
theorem exists_small_reciprocal {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 / (n + 1 : ℝ) < ε := by
  obtain ⟨n, hn⟩ := archimedean ε 1 hε

  refine ⟨n, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  linarith

private theorem integer_step (x : ℝ) : ∃ m : ℤ, x < m ∧ (m : ℝ) ≤ x + 1 := by
  obtain ⟨k, hk⟩ := exists_nat_above (-x)
  obtain ⟨n, hn, hmin⟩ := exists_least_nat {n : ℕ | x + k < n} (exists_nat_above (x + k))
  change x + k < n at hn

  have hle : (n : ℝ) ≤ x + k + 1 := by
    cases n with
    | zero =>
      rw [Nat.cast_zero]
      linarith

    | succ n =>
      have hprev : (n : ℝ) ≤ x + k :=
        le_of_not_gt (fun h => (Nat.lt_succ_self n).not_ge (hmin (a := n) h))

      rw [Nat.cast_succ]
      linarith

  refine ⟨(n : ℤ) - k, ?_, ?_⟩ <;> push_cast <;> linarith

/-- Theorem: between two distinct real numbers lies a rational number. -/
theorem exists_rat_between {a b : ℝ} (hab : a < b) :
    ∃ q : ℚ, a < q ∧ (q : ℝ) < b := by
  obtain ⟨n, hn⟩ := archimedean (b - a) 1 (sub_pos.mpr hab)

  have hn0 : 0 < (n : ℝ) := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hab.le)]

  obtain ⟨m, hm, hm'⟩ := integer_step (a * n)

  refine ⟨(m : ℚ) / n, ?_⟩
  push_cast
  rw [lt_div_iff₀ hn0, div_lt_iff₀ hn0]
  exact ⟨hm, by linarith⟩

end MathematicalAnalysis.TheRealAndComplexNumberSystems
