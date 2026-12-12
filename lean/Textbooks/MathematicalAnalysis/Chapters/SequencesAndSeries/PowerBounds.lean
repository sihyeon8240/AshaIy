module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Textbooks.MathematicalAnalysis.Chapters.TheRealAndComplexNumberSystems.PositiveRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

namespace MathematicalAnalysis.SequencesAndSeries

open MathematicalAnalysis.TheRealAndComplexNumberSystems

/-- Lemma: powers of a real number greater than one are unbounded. -/
theorem exists_power_above (a : ℝ) {b : ℝ} (hb : 1 < b) : ∃ n : ℕ, a < b ^ n := by
  have hbound : ∀ n : ℕ, 1 + n * (b - 1) ≤ b ^ n := by
    intro n
    induction n with
    | zero => simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, le_refl]
    | succ n ih =>
      have hstep := mul_le_mul_of_nonneg_right ih (zero_le_one.trans hb.le)
      have hsq := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (b - 1))

      rw [Nat.cast_succ, pow_succ]
      linarith

  obtain ⟨n, hn⟩ := archimedean (b - 1) a (sub_pos.mpr hb)
  exact ⟨n, by linarith [hbound n]⟩

/-- Lemma: powers of a nonnegative real below one are arbitrarily small. -/
theorem exists_small_power {ε q : ℝ} (hε : 0 < ε) (hq : 0 ≤ q) (hq1 : q < 1) :
    ∃ n : ℕ, q ^ n < ε := by
  rcases hq.eq_or_lt with he | hp

  · exact ⟨1, by rwa [pow_one, ← he]⟩

  obtain ⟨n, hn⟩ := exists_power_above ε⁻¹ (one_lt_inv₀ hp |>.mpr hq1)
  rw [inv_pow] at hn
  exact ⟨n, (inv_lt_inv₀ hε (pow_pos hp n)).mp hn⟩

/-- Lemma: the positive root agrees with the reciprocal-exponent notation. -/
theorem positive_root_spec {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < x ^ ((n + 1 : ℝ)⁻¹) ∧ (x ^ ((n + 1 : ℝ)⁻¹)) ^ (n + 1) = x := by
  obtain ⟨y, ⟨hy, he⟩, _⟩ := existsUnique_positive_root hx (Nat.succ_pos n)

  have hr : x ^ ((n + 1 : ℝ)⁻¹) = y := by
    rw [← he, ← Real.rpow_natCast_mul hy.le, Nat.cast_succ,
      mul_inv_cancel₀ (by positivity), Real.rpow_one]

  rw [hr]
  exact ⟨hy, he⟩

/-- Lemma: the root identity also holds at zero. -/
theorem root_spec {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ x ^ ((n + 1 : ℝ)⁻¹) ∧ (x ^ ((n + 1 : ℝ)⁻¹)) ^ (n + 1) = x := by
  rcases hx.eq_or_lt with he | hp

  · rw [← he, Real.zero_rpow (by positivity), zero_pow (Nat.succ_ne_zero n)]
    exact ⟨le_rfl, rfl⟩

  · obtain ⟨hpos, heq⟩ := positive_root_spec hp n
    exact ⟨hpos.le, heq⟩

/-- Lemma: positive integer powers reflect order on the nonnegative half-line. -/
theorem le_of_power_le {x y : ℝ} {n : ℕ} (hy : 0 ≤ y)
    (h : x ^ (n + 1) ≤ y ^ (n + 1)) : x ≤ y := by
  by_contra! hlt
  exact (pow_lt_pow_left₀ hlt hy (Nat.succ_ne_zero n)).not_ge h

/-- Lemma: an upper bound on a power gives a strict upper bound on its root. -/
theorem root_lt_of_lt_power {x y : ℝ} {n : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x < y ^ (n + 1)) : x ^ ((n + 1 : ℝ)⁻¹) < y := by
  by_contra! hle

  have hpow := pow_le_pow_left₀ hy hle (n + 1)
  rw [(root_spec hx n).2] at hpow
  exact h.not_ge hpow

end MathematicalAnalysis.SequencesAndSeries
