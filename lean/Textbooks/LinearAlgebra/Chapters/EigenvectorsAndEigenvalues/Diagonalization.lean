module

public import Textbooks.LinearAlgebra.Chapters.EigenvectorsAndEigenvalues.Eigenvectors
public import Mathlib.Algebra.Group.Conj

public section

namespace LinearAlgebra.EigenvectorsAndEigenvalues

open Module
open scoped Matrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

/-- Definition: a matrix is diagonalizable when its action on coordinate vectors is. -/
abbrev IsDiagonalizableMatrix (A : Matrix (Fin n) (Fin n) K) : Prop :=
  IsDiagonalizable A.mulVecLin

/-- Definition: similar matrices are conjugate by an invertible matrix. -/
theorem isConj_iff_exists_conjugate (A D : Matrix (Fin n) (Fin n) K) :
    IsConj D A ↔ ∃ P : (Matrix (Fin n) (Fin n) K)ˣ,
      D = (↑(P⁻¹) : Matrix (Fin n) (Fin n) K) * A * P.val := by
  constructor
  · rintro ⟨P, hP⟩
    change P.val * D = A * P.val at hP
    refine ⟨P, ?_⟩
    rw [mul_assoc, ← hP, ← mul_assoc, Units.inv_mul, one_mul]

  · rintro ⟨P, rfl⟩
    refine ⟨P, ?_⟩
    change P.val * ((P⁻¹).val * A * P.val) = A * P.val
    rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]

/-- Proposition: the columns of a diagonalizing matrix have the indicated eigenvalues. -/
theorem hasEigenvector_col_of_mul_diagonal (A : Matrix (Fin n) (Fin n) K)
    (P : (Matrix (Fin n) (Fin n) K)ˣ) (μ : Fin n → K)
    (h : P.val * Matrix.diagonal μ = A * P.val) (j : Fin n) :
    End.HasEigenvector A.mulVecLin (μ j) (fun i => P.val i j) := by
  have hP : Matrices.IsNonsingular P.val := ⟨↑(P⁻¹), Units.mul_inv P, Units.inv_mul P⟩
  have hcols := (LinearMapsAndMatrices.isNonsingular_iff_linearIndependent _).mp hP
  refine hasEigenvector_iff.mpr ⟨?_, hcols.ne_zero j⟩
  funext i
  have hij := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) h
  rw [Matrix.mul_diagonal, Matrix.mul_apply] at hij
  simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    mul_comm (μ j)] using hij.symm

/-- Theorem: a matrix is diagonalizable exactly when it is similar to a diagonal matrix. -/
theorem isDiagonalizableMatrix_iff (A : Matrix (Fin n) (Fin n) K) :
    IsDiagonalizableMatrix A ↔ ∃ μ : Fin n → K, IsConj (Matrix.diagonal μ) A := by
  classical
  let c := Pi.basisFun K (Fin n)
  have hr : finrank K (Fin n → K) = n := by simp
  have hc : LinearMap.toMatrix c c A.mulVecLin = A := by
    rw [LinearMapsAndMatrices.toMatrix_standard]
    apply LinearMapsAndMatrices.mulVecLin_injective
    exact LinearMapsAndMatrices.mulVecLin_toMatrix' _
  constructor
  · rintro ⟨b, hb⟩
    let d := b.reindex (finCongr hr)
    have hs : IsSpectralBasis A.mulVecLin d := fun i => by
      simpa [d] using hb ((finCongr hr).symm i)
    choose μ hμ using hs
    have hd := (toMatrix_eq_diagonal_iff d A.mulVecLin μ).mpr hμ
    obtain ⟨P, hP, h⟩ := LinearMapsAndMatrices.exists_matrix_conjugacy c d A.mulVecLin
    let u : (Matrix (Fin n) (Fin n) K)ˣ :=
      ⟨P, Matrices.inverse hP, (Matrices.inverse_spec hP).1, (Matrices.inverse_spec hP).2⟩
    rw [hd, hc] at h
    exact ⟨μ, (isConj_iff_exists_conjugate A _).mpr ⟨u, h⟩⟩

  · rintro ⟨μ, P, h⟩
    have hP : Matrices.IsNonsingular P.val := ⟨↑(P⁻¹), Units.mul_inv P, Units.inv_mul P⟩
    have hi := (LinearMapsAndMatrices.isNonsingular_iff_linearIndependent _).mp hP
    have hb := VectorSpaces.independent_card_finrank_is_basis hi
      ((Fintype.card_fin n).trans hr.symm)
    obtain ⟨b, hb⟩ := (VectorSpaces.finiteBasis_iff _).mp hb
    refine ⟨b.reindex (finCongr hr.symm), fun i => ⟨μ ((finCongr hr.symm).symm i), ?_⟩⟩
    rw [Basis.reindex_apply, congrFun hb]
    exact hasEigenvector_col_of_mul_diagonal A P μ h _

/-- Corollary: the matrices of the same operator in two bases are similar. -/
theorem isConj_toMatrix (b c : Basis (Fin n) K V) (A : End K V) :
    IsConj (LinearMap.toMatrix c c A) (LinearMap.toMatrix b b A) := by
  obtain ⟨P, hP, h⟩ := LinearMapsAndMatrices.exists_matrix_conjugacy b c A
  let u : (Matrix (Fin n) (Fin n) K)ˣ :=
    ⟨P, Matrices.inverse hP, (Matrices.inverse_spec hP).1, (Matrices.inverse_spec hP).2⟩
  exact (isConj_iff_exists_conjugate _ _).mpr ⟨u, h⟩

end LinearAlgebra.EigenvectorsAndEigenvalues
