module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Textbooks.LinearAlgebra.Chapters.LinearMapsAndMatrices.ChangeOfBasis

import Mathlib.Tactic.FinCases

public section

namespace LinearAlgebra.EigenvectorsAndEigenvalues

open Module
open scoped BigOperators Matrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Definition: the eigenspace is the subspace cut out by the eigenvector equation. -/
theorem mem_eigenspace_iff {A : End K V} {μ : K} {v : V} :
    v ∈ A.eigenspace μ ↔ A v = μ • v :=
  Module.End.mem_eigenspace_iff

/-- Definition: an eigenvector satisfies the eigenvector equation and is nonzero. -/
theorem hasEigenvector_iff {A : End K V} {μ : K} {v : V} :
    A.HasEigenvector μ v ↔ A v = μ • v ∧ v ≠ 0 :=
  and_congr_left fun _ => mem_eigenspace_iff

/-- Definition: a scalar is an eigenvalue exactly when its eigenspace is nonzero. -/
theorem hasEigenvalue_iff {A : End K V} {μ : K} :
    A.HasEigenvalue μ ↔ A.eigenspace μ ≠ ⊥ :=
  Iff.rfl

/-- Proposition: a nonzero eigenvector determines its eigenvalue uniquely. -/
theorem eigenvalue_unique {A : End K V} {μ ν : K} {v : V}
    (hμ : A.HasEigenvector μ v) (hν : A.HasEigenvector ν v) : μ = ν := by
  have h : (μ - ν) • v = 0 := by
    rw [sub_smul, ← hμ.apply_eq_smul, ← hν.apply_eq_smul, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hμ.2)

/-- Theorem: the eigenspace consists of zero and the eigenvectors for the given scalar. -/
theorem coe_eigenspace (A : End K V) (μ : K) :
    (A.eigenspace μ : Set V) = {0} ∪ {v | A.HasEigenvector μ v} := by
  ext v
  by_cases hv : v = 0
  · simp [hv]
  · simp only [Set.mem_union, Set.mem_singleton_iff, hv, false_or, Set.mem_ofPred_eq,
      SetLike.mem_coe]
    exact ⟨fun h => ⟨h, hv⟩, fun h => h.1⟩

/-- Theorem: eigenvectors belonging to pairwise distinct eigenvalues are linearly independent. -/
theorem linearIndependent_eigenvectors {ι : Type*} [Fintype ι]
    {A : End K V} {μ : ι → K} {v : ι → V} (hμ : Function.Injective μ)
    (hv : ∀ i, A.HasEigenvector (μ i) (v i)) : LinearIndependent K v := by
  classical
  apply linearIndependent_iff'.mpr
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert j s hj ih =>
    intro c hc
    let B : End K V := A - μ j • 1
    have hB (i : ι) : B (v i) = (μ i - μ j) • v i := by
      simp only [B, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
        (hv i).apply_eq_smul, sub_smul]

    have hrelation : ∑ i ∈ s, (c i * (μ i - μ j)) • v i = 0 := by
      have h := congrArg B hc
      simpa only [map_sum, map_smul, map_add, map_zero, Finset.sum_insert hj, hB,
        sub_self, zero_smul, smul_zero, zero_add, smul_smul] using h

    have hzero (i : ι) (hi : i ∈ s) : c i = 0 :=
      (mul_eq_zero.mp (ih _ hrelation i hi)).resolve_right
        (sub_ne_zero.mpr fun h => hj (hμ h ▸ hi))

    have htail : ∑ i ∈ s, c i • v i = 0 := by
      exact Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_smul]

    rw [Finset.sum_insert hj, htail, add_zero] at hc
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (smul_eq_zero.mp hc).resolve_right (hv i).2
    · exact hzero i hi

/-- Corollary: the sum of two eigenvectors for distinct eigenvalues is not an eigenvector. -/
theorem not_hasEigenvector_add {A : End K V} {μ ν ξ : K} {v w : V}
    (hv : A.HasEigenvector μ v) (hw : A.HasEigenvector ν w) (hμν : μ ≠ ν) :
    ¬A.HasEigenvector ξ (v + w) := by
  have hinj : Function.Injective (![μ, ν] : Fin 2 → K) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  have he (i : Fin 2) : A.HasEigenvector (![μ, ν] i) (![v, w] i) := by
    fin_cases i
    · exact hv
    · exact hw
  have hi := linearIndependent_eigenvectors hinj he
  intro h
  have hrel : (μ - ξ) • v + (ν - ξ) • w = 0 := by
    rw [sub_smul, sub_smul, ← hv.apply_eq_smul, ← hw.apply_eq_smul,
      sub_add_sub_comm, ← map_add, ← smul_add, h.apply_eq_smul, sub_self]
  have hz := Fintype.linearIndependent_iff.mp hi ![μ - ξ, ν - ξ]
    (by simpa [Fin.sum_univ_two] using hrel)
  exact hμν ((sub_eq_zero.mp (hz 0)).trans (sub_eq_zero.mp (hz 1)).symm)

/-- Definition: a spectral basis consists of eigenvectors of the operator. -/
@[expose]
def IsSpectralBasis {ι : Type*} (A : End K V) (b : Basis ι K V) : Prop :=
  ∀ i, ∃ μ, A.HasEigenvector μ (b i)

/-- Definition: a finite-dimensional operator is diagonalizable if it has a spectral basis. -/
@[expose]
def IsDiagonalizable [Module.Finite K V] (A : End K V) : Prop :=
  ∃ b : Basis (Fin (finrank K V)) K V, IsSpectralBasis A b

/-- Corollary: a full family of eigenvectors with distinct eigenvalues is a spectral basis. -/
theorem exists_spectralBasis_of_injective_eigenvalues [Module.Finite K V]
    {ι : Type*} [Fintype ι] {A : End K V} {μ : ι → K} {v : ι → V}
    (hμ : Function.Injective μ) (hv : ∀ i, A.HasEigenvector (μ i) (v i))
    (hc : Fintype.card ι = finrank K V) :
    ∃ b : Basis ι K V, ⇑b = v ∧ IsSpectralBasis A b := by
  have h := VectorSpaces.independent_card_finrank_is_basis
    (linearIndependent_eigenvectors hμ hv) hc
  obtain ⟨b, hb⟩ := (VectorSpaces.finiteBasis_iff v).mp h
  refine ⟨b, hb, fun i => ⟨μ i, ?_⟩⟩
  exact (congrFun hb i).symm ▸ hv i

/-- Corollary: a full family of distinct eigenvalues makes the operator diagonalizable. -/
theorem isDiagonalizable_of_injective_eigenvalues [Module.Finite K V]
    {A : End K V} {μ : Fin (finrank K V) → K} (hμ : Function.Injective μ)
    (hv : ∀ i, A.HasEigenvalue (μ i)) : IsDiagonalizable A := by
  choose v hv using fun i => (hv i).exists_hasEigenvector
  obtain ⟨b, _, hb⟩ :=
    exists_spectralBasis_of_injective_eigenvalues hμ hv (Fintype.card_fin _)
  exact ⟨b, hb⟩

/-- Proposition: a basis diagonalizes the operator exactly when its vectors satisfy
the eigenvector equations with the given diagonal entries. -/
theorem toMatrix_eq_diagonal_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι K V) (A : End K V) (μ : ι → K) :
    LinearMap.toMatrix b b A = Matrix.diagonal μ ↔
      ∀ i, A.HasEigenvector (μ i) (b i) := by
  have hrepr (i : ι) :
      b.repr (μ i • b i) = Finsupp.single i (μ i) := by
    rw [map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
  constructor
  · intro h i
    refine hasEigenvector_iff.mpr ⟨b.repr.injective ?_, b.ne_zero i⟩
    ext j
    rw [hrepr, ← LinearMap.toMatrix_apply, h, Matrix.diagonal_apply, Finsupp.single_apply]
    by_cases hij : j = i
    · subst j
      simp
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]

  · intro h
    ext i j
    rw [LinearMap.toMatrix_apply, (h j).apply_eq_smul, hrepr,
      Matrix.diagonal_apply, Finsupp.single_apply]
    by_cases hij : i = j
    · subst i
      simp
    · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij]

/-- Lemma: taking coordinates in a basis transports the eigenvector equation and
preserves nonzeroness. -/
theorem hasEigenvector_toMatrix_iff {n : ℕ} (b : Basis (Fin n) K V)
    (A : End K V) (μ : K) (x : Fin n → K) :
    End.HasEigenvector (LinearMap.toMatrix b b A).mulVecLin μ x ↔
      A.HasEigenvector μ (b.equivFun.symm x) := by
  let v := b.equivFun.symm x
  have hx : b.equivFun v = x := b.equivFun.apply_symm_apply x
  have hA : (LinearMap.toMatrix b b A).mulVecLin x = b.equivFun (A v) := by
    rw [← hx]
    exact LinearMapsAndMatrices.toMatrix_mulVec_repr b b A v

  rw [hasEigenvector_iff, hasEigenvector_iff, hA]
  change b.equivFun (A v) = μ • x ∧ x ≠ 0 ↔ A v = μ • v ∧ v ≠ 0
  rw [← hx, ← map_smul, ← map_zero b.equivFun]
  simp only [ne_eq, b.equivFun.injective.eq_iff]

end LinearAlgebra.EigenvectorsAndEigenvalues
