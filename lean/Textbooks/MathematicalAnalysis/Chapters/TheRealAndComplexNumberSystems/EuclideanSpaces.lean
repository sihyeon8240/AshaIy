module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

namespace MathematicalAnalysis.TheRealAndComplexNumberSystems

variable {n : ℕ} (x y : EuclideanSpace ℝ (Fin n))

/-- Lemma: each coordinate is bounded by the Euclidean norm. -/
theorem coordinate_le_norm (j : Fin n) : ‖x j‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq]

  exact Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)

/-- Lemma: a coordinate distance is bounded by the Euclidean distance. -/
theorem coordinate_dist_le (j : Fin n) : dist (x j) (y j) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  exact coordinate_le_norm (x - y) j

/-- Theorem: the Cauchy-Schwarz inequality in Euclidean space. -/
theorem cauchy_schwarz : |inner ℝ x y| ≤ ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0

  · rw [hx, inner_zero_left, abs_zero, norm_zero, zero_mul]

  let t := inner ℝ x y / ‖x‖ ^ 2
  have ht : t * ‖x‖ ^ 2 = inner ℝ x y :=
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))

  have hrem : 0 ≤ inner ℝ (y - t • x) (y - t • x) := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _

  rw [inner_sub_sub_self, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm x y,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ht] at hrem

  have hbound : 0 ≤ ‖y‖ ^ 2 - t * inner ℝ x y := by linarith
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow]

  calc
    inner ℝ x y ^ 2 = ‖x‖ ^ 2 * (t * inner ℝ x y) := by
      rw [← mul_assoc, mul_comm (‖x‖ ^ 2), ht, sq]
    _ ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (sub_nonneg.mp hbound) (sq_nonneg _)

/-- Theorem: the Euclidean norm satisfies the triangle inequality. -/
theorem euclidean_triangle : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := by
  have h := (le_abs_self _).trans (cauchy_schwarz x y)

  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x y]
  linarith

end MathematicalAnalysis.TheRealAndComplexNumberSystems
