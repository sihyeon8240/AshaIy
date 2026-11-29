module

public import Textbooks.LinearAlgebra.Chapters.EigenvectorsAndEigenvalues.CharacteristicPolynomial
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Textbooks.LinearAlgebra.Chapters.ScalarProductsAndOrthogonality.GramSchmidt

public section

namespace LinearAlgebra.EigenvectorsAndEigenvalues

open Module
open scoped BigOperators Matrix

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- Lemma: a Hermitian matrix induces a symmetric operator for the coordinate inner product. -/
theorem isSymmetric_toEuclideanLin {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    (A.toEuclideanLin).IsSymmetric := by
  intro x y
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
  rw [Matrix.star_mulVec, hA.eq, dotProduct_comm y.ofLp, ← Matrix.dotProduct_mulVec,
    dotProduct_comm]

/-- Lemma: the coordinate vector of a Euclidean eigenvector satisfies the matrix eigenvalue
equation, and conversely. -/
theorem hasEigenvector_toEuclideanLin_iff (A : Matrix ι ι 𝕜) (μ : 𝕜)
    (x : EuclideanSpace 𝕜 ι) :
    End.HasEigenvector A.toEuclideanLin μ x ↔ End.HasEigenvector A.mulVecLin μ x.ofLp := by
  rw [hasEigenvector_iff, hasEigenvector_iff]
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨congrArg WithLp.ofLp h, fun hz => hx (WithLp.ofLp_injective _ hz)⟩
  · rintro ⟨h, hx⟩
    exact ⟨WithLp.ofLp_injective _ h, fun hz => hx (congrArg WithLp.ofLp hz)⟩

/-- Lemma: symmetry forces the eigenvalue of a nonzero eigenvector to equal its conjugate. -/
theorem star_eq_of_hasEigenvector {A : End 𝕜 E} (hA : A.IsSymmetric)
    {μ : 𝕜} {v : E} (hv : A.HasEigenvector μ v) : star μ = μ := by
  have h := hA v v
  rw [hv.apply_eq_smul, inner_smul_left, inner_smul_right, starRingEnd_apply] at h
  exact mul_right_cancel₀ (inner_self_ne_zero.mpr hv.2) h

/-- Theorem: every eigenvalue of a Hermitian operator is real. -/
theorem im_eq_zero_of_hasEigenvalue {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {A : End ℂ V} (hA : A.IsSymmetric) {μ : ℂ} (hμ : A.HasEigenvalue μ) : μ.im = 0 := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  exact Complex.conj_eq_iff_im.mp (star_eq_of_hasEigenvector hA hv)

section RealSymmetric

variable {n : ℕ}

/-- Theorem: a complex eigenvector of a real symmetric matrix has a real eigenvalue.
Its real and imaginary parts satisfy the real eigenvector equation, and at least one is nonzero. -/
theorem complex_eigenvector_of_real_symmetric {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {μ : ℂ} {z : Fin n → ℂ}
    (hz : End.HasEigenvector (A.map Complex.ofReal).mulVecLin μ z) :
    μ.im = 0 ∧
      (fun i => (z i).re) ∈ End.eigenspace A.mulVecLin μ.re ∧
      (fun i => (z i).im) ∈ End.eigenspace A.mulVecLin μ.re ∧
      ((fun i => (z i).re) ≠ 0 ∨ (fun i => (z i).im) ≠ 0) := by
  have hH : (A.map Complex.ofReal).IsHermitian := by
    ext i j
    have hij := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i j) hA.eq
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal, Matrix.transpose_apply] at hij ⊢
    rw [hij]
  have hv := (hasEigenvector_toEuclideanLin_iff
    (A.map Complex.ofReal) μ (WithLp.toLp 2 z)).mpr hz
  have hμ := im_eq_zero_of_hasEigenvalue (isSymmetric_toEuclideanLin hH)
    (End.hasEigenvalue_of_hasEigenvector hv)

  refine ⟨hμ, mem_eigenspace_iff.mpr ?_, mem_eigenspace_iff.mpr ?_, ?_⟩
  · funext i
    have hi := congrArg (fun x : Fin n → ℂ => (x i).re) hz.apply_eq_smul
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Pi.smul_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hμ] at hi ⊢
    exact hi

  · funext i
    have hi := congrArg (fun x : Fin n → ℂ => (x i).im) hz.apply_eq_smul
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Pi.smul_apply, smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, hμ] at hi ⊢
    exact hi

  · by_contra! h
    apply hz.2
    funext i
    apply Complex.ext
    · exact congrFun h.1 i
    · exact congrFun h.2 i

/-- Theorem: a real symmetric matrix of positive size has a real eigenvector. -/
theorem exists_eigenvector_real_symmetric {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hn : 0 < n) : ∃ μ x, End.HasEigenvector A.mulVecLin μ x := by
  obtain ⟨μ, hμ⟩ := exists_eigenvalue_matrix_complex (A.map Complex.ofReal) hn
  obtain ⟨z, hz⟩ := hμ.exists_hasEigenvector
  obtain ⟨_, hre, him, hre0 | him0⟩ := complex_eigenvector_of_real_symmetric hA hz
  · exact ⟨μ.re, _, hre, hre0⟩
  · exact ⟨μ.re, _, him, him0⟩

/-- Theorem: a symmetric operator of a nonzero finite-dimensional real inner-product space
has a nonzero eigenvector. -/
theorem exists_eigenvector_symmetric {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Module.Finite ℝ V] [Nontrivial V] {A : End ℝ V} (hA : A.IsSymmetric) :
    ∃ μ v, A.HasEigenvector μ v := by
  obtain ⟨b, hb⟩ := ScalarProductsAndOrthogonality.exists_orthonormal_basis (𝕜 := ℝ) (E := V)
  let c := b.toOrthonormalBasis hb
  let M := LinearMap.toMatrix b b A
  have hentry (i j : Fin (finrank ℝ V)) : M i j = inner ℝ (b i) (A (b j)) := by
    change LinearMap.toMatrix b b A i j = _
    rw [LinearMap.toMatrix_apply]
    have h := c.repr_apply_apply (A (b j)) i
    rw [show c i = b i from congrFun (b.coe_toOrthonormalBasis hb) i] at h
    exact h
  have hM : M.IsSymm := by
    ext i j
    change M j i = M i j
    calc
      M j i = inner ℝ (b j) (A (b i)) := hentry j i
      _ = inner ℝ (A (b j)) (b i) := (hA _ _).symm
      _ = inner ℝ (b i) (A (b j)) := real_inner_comm _ _
      _ = M i j := (hentry i j).symm
  obtain ⟨μ, x, hx⟩ := exists_eigenvector_real_symmetric hM Module.finrank_pos
  exact ⟨μ, b.equivFun.symm x, (hasEigenvector_toMatrix_iff b A μ x).mp hx⟩

end RealSymmetric

end LinearAlgebra.EigenvectorsAndEigenvalues
