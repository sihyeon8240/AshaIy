module

public import Textbooks.MathematicalAnalysis.Chapters.TheRealAndComplexNumberSystems.OrderedSets
public import Mathlib.Algebra.Order.Field.Rat

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace MathematicalAnalysis.TheRealAndComplexNumberSystems

open Set

/-- Proposition: order is compatible with addition and positive products. -/
theorem ordered_field_laws {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (∀ x y z : K, y < z → x + y < x + z) ∧
    (∀ x y : K, 0 < x → 0 < y → 0 < x * y) :=
  ⟨fun _ _ _ h => add_lt_add_right h _, fun _ _ => mul_pos⟩

/-- Theorem: each rational number is less than some integer. -/
theorem exists_int_gt_rat (q : ℚ) : ∃ m : ℤ, q < m := by
  let m : ℤ := q.num.natAbs + 1
  have hm : 0 < m := by omega
  have hnum : q.num < m := by omega

  refine ⟨m, ?_⟩
  rw [← q.num_div_den, div_lt_iff₀ (by exact_mod_cast q.den_pos : (0 : ℚ) < q.den)]

  have hden : 1 ≤ (q.den : ℤ) := by exact_mod_cast q.den_pos

  exact_mod_cast hnum.trans_le (le_mul_of_one_le_right hm.le hden)

private theorem even_of_square_even (a : ℤ) (ha : 2 ∣ a ^ 2) : 2 ∣ a := by
  by_contra h

  obtain ⟨b, hb⟩ : ∃ b : ℤ, a = 2 * b + 1 := ⟨a / 2, by omega⟩

  obtain ⟨k, hk⟩ := ha
  rw [hb] at hk

  have heq : 2 * (k - 2 * b ^ 2 - 2 * b) = 1 := by linarith
  omega

/-- Lemma: no rational square equals two. -/
theorem rat_sq_ne_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro h
  rw [← q.num_div_den, div_pow, div_eq_iff (by positivity)] at h

  have heq : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast h

  have ha := even_of_square_even q.num ⟨_, heq⟩
  obtain ⟨k, hk⟩ := ha
  rw [hk] at heq

  have hb := even_of_square_even (q.den : ℤ) ⟨k ^ 2, by linarith⟩

  have hcommon : 2 ∣ q.num.natAbs.gcd q.den := by
    apply Nat.dvd_gcd

    · exact Int.natAbs_dvd_natAbs.mpr (show 2 ∣ q.num from ⟨k, hk⟩)
    · exact_mod_cast hb

  rw [q.reduced.gcd_eq_one] at hcommon
  omega

private theorem improve_rat (x : ℚ) (hx : 0 ≤ x) :
    ∃ y : ℚ, 0 ≤ y ∧ (x ^ 2 < 2 → x < y ∧ y ^ 2 < 2) ∧
      (2 < x ^ 2 → y < x ∧ 2 < y ^ 2) := by
  let y := (2 * x + 2) / (x + 2)
  have hd : 0 < x + 2 := by linarith

  have hstep : (y - x) * (x + 2) = 2 - x ^ 2 := by
    dsimp [y]
    field_simp
    ring

  have hsquare : (y ^ 2 - 2) * (x + 2) ^ 2 = 2 * (x ^ 2 - 2) := by
    dsimp [y]
    field_simp
    ring

  refine ⟨y, div_nonneg (by linarith) hd.le, ?_, ?_⟩

  · intro h
    constructor

    · by_contra! hy
      linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hd.le]

    · by_contra! hy
      linarith [mul_nonneg (sub_nonneg.mpr hy) (sq_nonneg (x + 2))]

  · intro h
    constructor

    · by_contra! hy
      linarith [mul_nonneg (sub_nonneg.mpr hy) hd.le]

    · by_contra! hy
      linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (sq_nonneg (x + 2))]

/-- Theorem: the rationals lack the least-upper-bound property. -/
theorem not_complete_rat : ¬ HasLeastUpperBoundProperty ℚ := by
  intro h

  let S := {x : ℚ | 0 ≤ x ∧ x ^ 2 < 2}
  have hzero : 0 ∈ S := ⟨le_rfl, by norm_num⟩

  have hb : BddAbove S := by
    refine ⟨2, ?_⟩
    rintro x ⟨_, hx⟩
    nlinarith [sq_nonneg (x - 1)]

  obtain ⟨x, hx⟩ := h S ⟨0, hzero⟩ hb
  obtain ⟨y, hy, hlt, hgt⟩ := improve_rat x (hx.1 hzero)

  rcases lt_or_gt_of_ne (rat_sq_ne_two x) with hsmall | hlarge

  · obtain ⟨hxy, hs⟩ := hlt hsmall
    exact hxy.not_ge (hx.1 (show y ∈ S from ⟨hy, hs⟩))

  · obtain ⟨hyx, hs⟩ := hgt hlarge

    apply hyx.not_ge
    apply hx.2
    rintro z ⟨hz, hz'⟩
    by_contra! hzy
    nlinarith

end MathematicalAnalysis.TheRealAndComplexNumberSystems
