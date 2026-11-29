module

public import Textbooks.LinearAlgebra.Chapters.EigenvectorsAndEigenvalues.SpectralBasis

import Mathlib.Tactic.Ring

public section

namespace LinearAlgebra.EigenvectorsAndEigenvalues

open Module
open scoped BigOperators Matrix

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- Lemma: the spectral coordinates of an image are scaled by their eigenvalues. -/
private theorem repr_apply_symmetric {A : End ℝ 𝔼} (hA : A.IsSymmetric)
    (b : OrthonormalBasis (Fin n) ℝ 𝔼) {μ : Fin n → ℝ}
    (hb : ∀ i, A.HasEigenvector (μ i) (b i)) (x : 𝔼) (i : Fin n) :
    b.repr (A x) i = μ i * b.repr x i := by
  rw [b.repr_apply_apply, ← hA, (hb i).apply_eq_smul, real_inner_smul_left, b.repr_apply_apply]

/-- Lemma: the squared norm is the sum of the squared spectral coordinates. -/
private theorem sum_sq_repr (b : OrthonormalBasis (Fin n) ℝ 𝔼) (x : 𝔼) :
    ∑ i, (b.repr x i) ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, star_trivial, pow_two]

/-- Lemma: the matrix quadratic form is the inner product with the image. -/
private theorem dotProduct_mulVec_eq_inner (A : Matrix (Fin n) (Fin n) ℝ) (x : 𝔼) :
    x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = inner ℝ x (A.toEuclideanLin x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

/-- Lemma: the quadratic form is a sum of squared spectral coordinates
weighted by eigenvalues. -/
private theorem dotProduct_mulVec_eq_sum {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (b : OrthonormalBasis (Fin n) ℝ 𝔼) {μ : Fin n → ℝ}
    (hb : ∀ i, End.HasEigenvector A.toEuclideanLin (μ i) (b i)) (x : 𝔼) :
    x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = ∑ i, μ i * (b.repr x i) ^ 2 := by
  have hs := isSymmetric_toEuclideanLin (Matrix.isHermitian_iff_isSymm.mpr hA)
  rw [dotProduct_mulVec_eq_inner, ← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, star_trivial, repr_apply_symmetric hs b hb]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Lemma: the quadratic form on an eigenvector is its eigenvalue times its squared norm. -/
private theorem quadratic_at_eigenvector (A : Matrix (Fin n) (Fin n) ℝ) {μ : ℝ} {x : 𝔼}
    (hx : End.HasEigenvector A.toEuclideanLin μ x) :
    x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = μ * ‖x‖ ^ 2 := by
  rw [dotProduct_mulVec_eq_inner, hx.apply_eq_smul, real_inner_smul_right,
    real_inner_self_eq_norm_sq]

/-- Corollary: the largest and smallest eigenvalues are the extrema of the quadratic form
on the unit sphere. A unit vector attains the maximum exactly when it belongs to the
largest eigenvalue. -/
theorem quadraticForm_extrema {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (b : OrthonormalBasis (Fin n) ℝ 𝔼) {μ : Fin n → ℝ}
    (hb : ∀ i, End.HasEigenvector A.toEuclideanLin (μ i) (b i))
    (imin imax : Fin n) (hmin : ∀ i, μ imin ≤ μ i) (hmax : ∀ i, μ i ≤ μ imax) :
    let values := (fun x : 𝔼 => x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) '' {x | ‖x‖ = 1}
    IsLeast values (μ imin) ∧ IsGreatest values (μ imax) ∧
      ∀ x : 𝔼, ‖x‖ = 1 → (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = μ imax ↔
        End.HasEigenvector A.toEuclideanLin (μ imax) x) := by
  let q := fun x : 𝔼 => x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)
  let values := q '' {x | ‖x‖ = 1}
  have hvalue (i : Fin n) : μ i ∈ values := by
    refine ⟨b i, b.orthonormal.1 i, ?_⟩
    change _ ⬝ᵥ _ = _
    rw [quadratic_at_eigenvector A (hb i), b.orthonormal.1 i, one_pow, mul_one]
  have hconst (x : 𝔼) (hx : ‖x‖ = 1) (c : ℝ) : ∑ i, c * (b.repr x i) ^ 2 = c := by
    rw [← Finset.mul_sum, sum_sq_repr, hx, one_pow, mul_one]

  refine ⟨⟨hvalue imin, ?_⟩, ⟨hvalue imax, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    change μ imin ≤ q x
    rw [show q x = _ from dotProduct_mulVec_eq_sum hA b hb x, ← hconst x hx (μ imin)]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _)

  · rintro _ ⟨x, hx, rfl⟩
    change q x ≤ μ imax
    rw [show q x = _ from dotProduct_mulVec_eq_sum hA b hb x, ← hconst x hx (μ imax)]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg _)

  · intro x hx
    constructor
    · intro he
      have hsum : ∑ i, (μ imax - μ i) * (b.repr x i) ^ 2 = 0 := by
        simp only [sub_mul, Finset.sum_sub_distrib, hconst x hx, ← dotProduct_mulVec_eq_sum hA b hb,
          he, sub_self]
      have hzero (i : Fin n) : (μ imax - μ i) * (b.repr x i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => mul_nonneg (sub_nonneg.mpr (hmax i)) (sq_nonneg _))).mp
          hsum i (Finset.mem_univ _)

      refine hasEigenvector_iff.mpr ⟨b.repr.injective ?_, ?_⟩
      · ext i
        rw [repr_apply_symmetric (isSymmetric_toEuclideanLin
          (Matrix.isHermitian_iff_isSymm.mpr hA)) b hb]
        rw [map_smul]
        change μ i * b.repr x i = μ imax * b.repr x i
        rcases mul_eq_zero.mp (hzero i) with hi | hi
        · rw [sub_eq_zero.mp hi]
        · rw [sq_eq_zero_iff.mp hi, mul_zero, mul_zero]
      · intro hz
        rw [hz, norm_zero] at hx
        exact zero_ne_one hx

    · intro he
      rw [quadratic_at_eigenvector A he, hx, one_pow, mul_one]

/-- Corollary: the quadratic form of a real symmetric matrix is positive on all nonzero
vectors exactly when every eigenvalue is positive. -/
theorem quadraticForm_pos_iff_eigenvalues_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (∀ x : 𝔼, x ≠ 0 → 0 < x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) ↔
      ∀ μ, End.HasEigenvalue A.toEuclideanLin μ → 0 < μ := by
  constructor
  · intro h μ hμ
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have hp := h x hx.2
    rw [quadratic_at_eigenvector A hx] at hp
    exact pos_of_mul_pos_left hp (sq_nonneg _)

  · intro h x hx
    obtain ⟨b, hb, he⟩ := exists_orthonormal_spectralBasis_symmetric
      (isSymmetric_toEuclideanLin (Matrix.isHermitian_iff_isSymm.mpr hA))
    let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
    let c := (b.toOrthonormalBasis hb).reindex e
    have hspec : IsSpectralBasis A.toEuclideanLin c.toBasis := fun i => by
      simpa [c, Basis.coe_toOrthonormalBasis] using he (e.symm i)
    choose μ hμ using hspec
    have hp (i : Fin n) : 0 < μ i := h _ (End.hasEigenvalue_of_hasEigenvector (hμ i))
    have hcoord : ∃ i, c.repr x i ≠ 0 := by
      by_contra! hz
      apply hx
      apply c.repr.injective
      rw [map_zero]
      ext i
      exact hz i

    rw [dotProduct_mulVec_eq_sum hA c hμ]
    obtain ⟨i, hi⟩ := hcoord
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j).le (sq_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (hp i) (sq_pos_of_ne_zero hi)⟩

end LinearAlgebra.EigenvectorsAndEigenvalues
