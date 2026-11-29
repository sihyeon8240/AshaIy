module

public import Textbooks.LinearAlgebra.Chapters.EigenvectorsAndEigenvalues.SpectralBasis

public section

namespace LinearAlgebra.EigenvectorsAndEigenvalues

open Module
open scoped Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Lemma: an orthonormal spectral basis gives a unitary change of coordinates. -/
private theorem conjugate_eq_diagonal_of_orthonormal_spectralBasis
    (A : Matrix (Fin n) (Fin n) 𝕜)
    (b : Basis (Fin (finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)))) 𝕜 (EuclideanSpace 𝕜 (Fin n)))
    (hb : Orthonormal 𝕜 b) (he : IsSpectralBasis A.toEuclideanLin b) :
    ∃ (U : Matrix (Fin n) (Fin n) 𝕜) (μ : Fin n → 𝕜),
      U ∈ Matrix.unitaryGroup (Fin n) 𝕜 ∧ Uᴴ = U⁻¹ ∧ Uᴴ * A * U = Matrix.diagonal μ := by
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := n))
  let d := (b.toOrthonormalBasis hb).reindex e
  let c := EuclideanSpace.basisFun (Fin n) 𝕜
  let U := c.toBasis.toMatrix d
  let Q := LinearMap.toMatrix c.toBasis d.toBasis (LinearMap.id : _ →ₗ[𝕜] _)
  have hU : Uᴴ * U = 1 := c.toMatrix_orthonormalBasis_conjTranspose_mul_self d
  have hP : LinearMap.toMatrix d.toBasis c.toBasis (LinearMap.id : _ →ₗ[𝕜] _) = U := by
    rw [LinearMap.toMatrix_id_eq_basis_toMatrix, OrthonormalBasis.coe_toBasis]
  have hQU : Q * U = 1 := by
    rw [← hP]
    exact LinearMapsAndMatrices.transition_mul_transition c.toBasis d.toBasis
  have hinv : Uᴴ = U⁻¹ := (Matrix.inv_eq_left_inv hU).symm
  have hQ : Q = Uᴴ := Matrix.left_inv_eq_left_inv hQU hU

  have hs : IsSpectralBasis A.toEuclideanLin d.toBasis := fun i => by
    simpa [d, Basis.coe_toOrthonormalBasis] using he (e.symm i)
  choose μ hμ using hs
  have hdiag := (toMatrix_eq_diagonal_iff d.toBasis A.toEuclideanLin μ).mpr hμ
  have hA : LinearMap.toMatrix c.toBasis c.toBasis A.toEuclideanLin = A := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have hchange := LinearMapsAndMatrices.toMatrix_change_basis c.toBasis d.toBasis A.toEuclideanLin
  rw [hdiag, hA, hP] at hchange
  change Matrix.diagonal μ = Q * A * U at hchange
  rw [hQ] at hchange
  exact ⟨U, μ, Matrix.mem_unitaryGroup_iff'.mpr hU, hinv, hchange.symm⟩

/-- Theorem: an orthogonal change of coordinates diagonalizes a real symmetric matrix. -/
theorem exists_orthogonal_conjugate_diagonal {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ),
      U ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ Uᵀ = U⁻¹ ∧ Uᵀ * A * U = Matrix.diagonal μ := by
  have h := isSymmetric_toEuclideanLin (Matrix.isHermitian_iff_isSymm.mpr hA)
  obtain ⟨b, hb, he⟩ := exists_orthonormal_spectralBasis_symmetric h
  obtain ⟨U, μ, hU, hi, hd⟩ := conjugate_eq_diagonal_of_orthonormal_spectralBasis A b hb he
  exact ⟨U, μ, hU,
    by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hi,
    by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hd⟩

/-- Theorem: a unitary change of coordinates diagonalizes a complex Hermitian matrix. -/
theorem exists_unitary_conjugate_diagonal {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ),
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ Uᴴ = U⁻¹ ∧ Uᴴ * A * U = Matrix.diagonal μ := by
  obtain ⟨b, hb, he⟩ := exists_orthonormal_spectralBasis_hermitian (isSymmetric_toEuclideanLin hA)
  exact conjugate_eq_diagonal_of_orthonormal_spectralBasis A b hb he

end LinearAlgebra.EigenvectorsAndEigenvalues
