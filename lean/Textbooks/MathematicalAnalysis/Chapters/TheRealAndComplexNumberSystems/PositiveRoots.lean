module

public import Textbooks.MathematicalAnalysis.Chapters.TheRealAndComplexNumberSystems.RealField

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

namespace MathematicalAnalysis.TheRealAndComplexNumberSystems

open Set

private theorem power_gap (n : ℕ) (R : ℝ) (hR : 0 < R) :
    ∃ C > (0 : ℝ), ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ R →
      y ^ n - x ^ n ≤ C * (y - x) := by
  induction n with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro x y _ hxy _
    simpa only [pow_zero, sub_self, one_mul] using sub_nonneg.mpr hxy

  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih

    refine ⟨R ^ n + C * R, by positivity, ?_⟩
    intro x y hx hxy hy

    have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hx.trans hxy) hy n)
      (sub_nonneg.mpr hxy)

    have h₂ := mul_le_mul (h x y hx hxy hy) (hxy.trans hy) hx
      (mul_nonneg hC.le (sub_nonneg.mpr hxy))

    rw [pow_succ, pow_succ]
    linarith

private theorem small_step {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 < C) :
    ∃ h : ℝ, 0 < h ∧ h < a ∧ C * h < b := by
  let m := min a (b / C)
  have hm : 0 < m := lt_min ha (div_pos hb hC)
  have hh := half_lt_self hm

  refine ⟨m / 2, half_pos hm, hh.trans_le (min_le_left _ _), ?_⟩
  rw [mul_comm, ← lt_div_iff₀ hC]
  exact hh.trans_le (min_le_right _ _)

private theorem root_of_cut {x y : ℝ} {n : ℕ}
    (hy : IsLUB {t : ℝ | 0 ≤ t ∧ t ^ n ≤ x} y) (hy0 : 0 < y) : y ^ n = x := by
  obtain ⟨C, hC, h⟩ := power_gap n (y + 1) (by linarith)

  rcases lt_trichotomy (y ^ n) x with hlt | he | hgt

  · obtain ⟨d, hd, hd1, hsmall⟩ := small_step zero_lt_one (sub_pos.mpr hlt) hC
    have hgap := h y (y + d) hy0.le (by linarith) (by linarith)
    have hpow : (y + d) ^ n ≤ x := by linarith

    have hbound : y + d ≤ y := hy.1 ⟨by linarith, hpow⟩
    linarith

  · exact he

  · obtain ⟨d, hd, hdy, hsmall⟩ := small_step hy0 (sub_pos.mpr hgt) hC
    have hgap := h (y - d) y (sub_nonneg.mpr hdy.le) (by linarith) (by linarith)
    have hpow : x < (y - d) ^ n := by linarith

    have hub : y - d ∈ upperBounds {t : ℝ | 0 ≤ t ∧ t ^ n ≤ x} := by
      rintro t ⟨_, ht⟩
      by_contra! htd
      exact hpow.not_ge ((pow_le_pow_left₀ (sub_nonneg.mpr hdy.le) htd.le n).trans ht)

    exact ((sub_lt_self y hd).not_ge (hy.2 hub)).elim

/-- Theorem: a positive real has a unique positive nth root for each positive n. -/
theorem existsUnique_positive_root {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    ∃! y : ℝ, 0 < y ∧ y ^ n = x := by
  let S := {t : ℝ | 0 ≤ t ∧ t ^ n ≤ x}
  let a := min x 1
  have ha : 0 < a := lt_min hx zero_lt_one

  have haS : a ∈ S := by
    have hpow := pow_le_pow_of_le_one ha.le (min_le_right x 1) (show 1 ≤ n from hn)
    rw [pow_one] at hpow
    exact ⟨ha.le, hpow.trans (min_le_left _ _)⟩

  have hb : BddAbove S := by
    refine ⟨max x 1, ?_⟩
    rintro t ⟨_, ht⟩
    rcases le_total t 1 with h | h

    · exact h.trans (le_max_right _ _)

    · have hpow := pow_le_pow_right₀ h (show 1 ≤ n from hn)
      rw [pow_one] at hpow
      exact (hpow.trans ht).trans (le_max_left _ _)

  obtain ⟨y, hy⟩ := real_complete_order S ⟨a, haS⟩ hb
  have hy0 := ha.trans_le (hy.1 haS)
  have he := root_of_cut hy hy0

  refine ⟨y, ⟨hy0, he⟩, ?_⟩
  rintro z ⟨hz, hz'⟩
  apply le_antisymm (hy.1 (show z ∈ S from ⟨hz.le, hz'.le⟩))
  by_contra! hzy
  exact (pow_lt_pow_left₀ hzy hz.le hn.ne').ne (hz'.trans he.symm)

end MathematicalAnalysis.TheRealAndComplexNumberSystems
