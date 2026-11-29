module

public import Textbooks.LinearAlgebra.Chapters.EigenvectorsAndEigenvalues.Diagonalization
public import Textbooks.LinearAlgebra.Chapters.Determinants.Characterization
public import Mathlib.LinearAlgebra.Charpoly.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic

public section

namespace LinearAlgebra.EigenvectorsAndEigenvalues

open Module Polynomial
open scoped BigOperators Matrix Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

/-- Definition: the characteristic polynomial is the determinant of the polynomial matrix
`XI - A`. -/
theorem charpoly_eq_det (A : Matrix (Fin n) (Fin n) K) :
    A.charpoly = (Matrix.scalar (Fin n) X - C.mapMatrix A).det :=
  rfl

/-- Lemma: evaluating the characteristic polynomial evaluates all entries before taking
the determinant. -/
theorem eval_charpoly (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    A.charpoly.eval μ = (Matrix.scalar (Fin n) μ - A).det := by
  rw [charpoly_eq_det, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.scalar_apply]
  · simp [Matrix.scalar_apply, hij]

/-- Theorem: an eigenvalue is a scalar for which subtracting its scalar operator
makes the endomorphism noninvertible. -/
theorem hasEigenvalue_iff_not_invertible [Module.Finite K V] (A : End K V) (μ : K) :
    A.HasEigenvalue μ ↔ ¬∃ e : V ≃ₗ[K] V, e.toLinearMap = A - μ • 1 := by
  rw [hasEigenvalue_iff, Module.End.eigenspace_def,
    LinearMappings.exists_linearEquiv_iff_ker_eq_bot _ rfl]

/-- Theorem: the eigenvalues of a matrix are the roots of its characteristic polynomial. -/
theorem hasEigenvalue_iff_isRoot (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    End.HasEigenvalue A.mulVecLin μ ↔ A.charpoly.IsRoot μ := by
  let B := Matrix.scalar (Fin n) μ - A
  have hker (x : Fin n → K) : B *ᵥ x = 0 ↔ A.mulVecLin x = μ • x := by
    have hscalar : Matrix.scalar (Fin n) μ *ᵥ x = μ • x := by
      funext i
      exact Matrix.mulVec_diagonal _ _ i
    change (Matrix.scalar (Fin n) μ - A) *ᵥ x = 0 ↔ _
    rw [Matrix.sub_mulVec, hscalar, sub_eq_zero, Matrix.mulVecLin_apply, eq_comm]
  rw [Polynomial.IsRoot, eval_charpoly, Determinants.det_eq_zero_iff_dependent]
  change End.HasEigenvalue A.mulVecLin μ ↔ ¬LinearIndependent K (Matrices.column B)
  constructor
  · intro h hB
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    have hs := (hker x).mpr hx.apply_eq_smul
    rw [Matrices.mulVec_eq_combination] at hs
    exact hx.2 (funext (Fintype.linearIndependent_iff.mp hB x hs))

  · intro h
    by_contra hn
    apply h
    apply Fintype.linearIndependent_iff.mpr
    intro x hx
    have hs := (hker x).mp ((Matrices.mulVec_eq_combination B x).trans hx)
    by_cases hz : x = 0
    · simp [hz]
    · exact (hn (Module.End.hasEigenvalue_of_hasEigenvector
        (hasEigenvector_iff.mpr ⟨hs, hz⟩))).elim

/-- Proposition: the characteristic polynomial is monic and has degree equal to the
size of the matrix. -/
theorem charpoly_monic_natDegree (A : Matrix (Fin n) (Fin n) K) :
    A.charpoly.Monic ∧ A.charpoly.natDegree = n := by
  let term (σ : Equiv.Perm (Fin n)) : K[X] :=
    (Equiv.Perm.sign σ : ℤ) • ∏ i, A.charmatrix (σ i) i
  have hsum : A.charpoly = ∑ σ, term σ := by
    rw [Matrix.charpoly, Determinants.det_apply]
    simp only [term, Units.smul_def]
  have hdiag : term 1 = ∏ i, (X - C (A i i)) := by
    simp [term, Matrix.charmatrix_apply_eq]
  have hm : (term 1).Monic := by
    rw [hdiag]
    exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (A i i)
  have hd : (term 1).natDegree = n := by
    rw [hdiag, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (A i i))]
    simp

  have hlt (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) : (term σ).natDegree < n := by
    have hi : ∃ i, σ i ≠ i := by
      by_contra! h
      exact hσ (Equiv.ext h)
    have hbound (i : Fin n) : (A.charmatrix (σ i) i).natDegree ≤ 1 := by
      by_cases h : σ i = i
      · rw [h, Matrix.charmatrix_apply_eq, natDegree_X_sub_C]
      · rw [Matrix.charmatrix_apply_ne _ _ _ h, natDegree_neg, natDegree_C]
        exact Nat.zero_le _
    obtain ⟨i, hi⟩ := hi
    have hi' : (A.charmatrix (σ i) i).natDegree < 1 := by
      rw [Matrix.charmatrix_apply_ne _ _ _ hi, natDegree_neg, natDegree_C]
      exact Nat.zero_lt_one
    calc
      (term σ).natDegree ≤ (∏ i, A.charmatrix (σ i) i).natDegree := natDegree_smul_le _ _
      _ ≤ ∑ i, (A.charmatrix (σ i) i).natDegree := natDegree_prod_le _ _
      _ < ∑ _i : Fin n, 1 :=
        Finset.sum_lt_sum (fun i _ => hbound i) ⟨i, Finset.mem_univ _, hi'⟩
      _ = n := by simp

  have hle : A.charpoly.natDegree ≤ n := by
    rw [hsum]
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    by_cases hσ : σ = 1
    · rw [hσ, hd]
    · exact (hlt σ hσ).le

  have hcoeff : A.charpoly.coeff n = 1 := by
    rw [hsum, finsetSum_coeff, Finset.sum_eq_single 1]
    · simpa only [Monic, leadingCoeff, hd] using hm
    · exact fun σ _ hσ => coeff_eq_zero_of_natDegree_lt (hlt σ hσ)
    · exact fun h => (h (Finset.mem_univ _)).elim
  have heq := natDegree_eq_of_le_of_coeff_ne_zero hle (hcoeff ▸ one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, heq, hcoeff], heq⟩

/-- Corollary: an `n × n` matrix has at most `n` distinct eigenvalues. -/
theorem card_le_of_eigenvalues (A : Matrix (Fin n) (Fin n) K) (s : Finset K)
    (hs : ∀ μ ∈ s, End.HasEigenvalue A.mulVecLin μ) : s.card ≤ n := by
  classical
  obtain ⟨hm, hd⟩ := charpoly_monic_natDegree A
  have hsubset : s ⊆ A.charpoly.roots.toFinset := by
    intro μ hμ
    rw [Multiset.mem_toFinset, mem_roots hm.ne_zero]
    exact (hasEigenvalue_iff_isRoot A μ).mp (hs μ hμ)
  exact ((Finset.card_le_card hsubset).trans
    ((Multiset.toFinset_card_le _).trans (card_roots' _))).trans_eq hd

/-- Theorem: a complex square matrix of positive size has an eigenvalue. -/
theorem exists_eigenvalue_matrix_complex (A : Matrix (Fin n) (Fin n) ℂ) (hn : 0 < n) :
    ∃ μ, End.HasEigenvalue A.mulVecLin μ := by
  obtain ⟨hm, hd⟩ := charpoly_monic_natDegree A
  have hdeg : 0 < A.charpoly.degree := by
    rw [degree_eq_natDegree hm.ne_zero, hd]
    exact_mod_cast hn
  -- Use the fundamental theorem of algebra for the nonconstant scalar polynomial.
  obtain ⟨μ, hμ⟩ := Complex.exists_root hdeg
  exact ⟨μ, (hasEigenvalue_iff_isRoot A μ).mpr hμ⟩

/-- Theorem: similar matrices have the same characteristic polynomial. -/
theorem charpoly_eq_of_isConj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι K} (h : IsConj A B) : A.charpoly = B.charpoly := by
  obtain ⟨P, hP⟩ := h
  let Q : (Matrix ι ι K[X])ˣ := Units.map C.mapMatrix.toMonoidHom P
  have hmul : B.charmatrix * Q.val = Q.val * A.charmatrix :=
    Matrix.charmatrix_mul_map_C_of_mul_eq_mul hP.eq.symm
  have hdet := congrArg Matrix.det hmul
  rw [Determinants.det_mul, Determinants.det_mul, mul_comm (Q.val.det)] at hdet
  have hne : Q.val.det ≠ 0 := by
    have hu := congrArg Matrix.det (Units.mul_inv Q)
    rw [Determinants.det_mul, Determinants.det_one] at hu
    exact fun hz => by simp [hz] at hu
  exact (mul_right_cancel₀ hne hdet).symm

/-- Definition: the characteristic polynomial of an endomorphism is the characteristic
polynomial of its matrix in any basis. -/
theorem charpoly_toMatrix [Module.Finite K V] (A : End K V) (b : Basis (Fin n) K V) :
    (LinearMap.toMatrix b b A).charpoly = A.charpoly := by
  classical
  let c := Module.Free.chooseBasis K V
  let e := c.indexEquiv b
  have hmatrix : LinearMap.toMatrix (c.reindex e) (c.reindex e) A =
      Matrix.reindex e e (LinearMap.toMatrix c c A) := by
    ext i j
    simp [LinearMap.toMatrix_apply, Basis.reindex_apply, Basis.repr_reindex]
  calc
    _ = (LinearMap.toMatrix (c.reindex e) (c.reindex e) A).charpoly :=
      charpoly_eq_of_isConj (isConj_toMatrix (c.reindex e) b A)
    _ = A.charpoly := by
      rw [hmatrix, Matrix.charpoly_reindex, LinearMap.charpoly_def]

/-- Corollary: a nonzero finite-dimensional complex space has an eigenvector for every
endomorphism. -/
theorem exists_eigenvector_complex {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module.Finite ℂ E] [Nontrivial E] (A : End ℂ E) :
    ∃ μ v, A.HasEigenvector μ v := by
  let b := VectorSpaces.finiteBasis (K := ℂ) (V := E)
  obtain ⟨μ, hμ⟩ := exists_eigenvalue_matrix_complex (LinearMap.toMatrix b b A)
    Module.finrank_pos
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  exact ⟨μ, b.equivFun.symm x, (hasEigenvector_toMatrix_iff b A μ x).mp hx⟩

end LinearAlgebra.EigenvectorsAndEigenvalues
