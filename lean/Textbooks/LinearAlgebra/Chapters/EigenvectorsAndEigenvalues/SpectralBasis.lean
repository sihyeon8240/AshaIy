module

public import Textbooks.LinearAlgebra.Chapters.EigenvectorsAndEigenvalues.SymmetricEigenvectors
public import Textbooks.LinearAlgebra.Chapters.ScalarProductsAndOrthogonality.OrthogonalComplements
public import Mathlib.Algebra.Module.Submodule.Invariant

import Textbooks.LinearAlgebra.Chapters.Determinants.Subdeterminants

public section

namespace LinearAlgebra.EigenvectorsAndEigenvalues

open Module Submodule
open scoped BigOperators

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- Definition: a subspace is invariant when the operator maps it into itself. -/
theorem mem_invtSubmodule_iff {A : End 𝕜 E} {W : Submodule 𝕜 E} :
    W ∈ A.invtSubmodule ↔ ∀ v ∈ W, A v ∈ W :=
  Iff.rfl

/-- Theorem: a symmetric operator preserves perpendicularity to an eigenvector. -/
theorem inner_eigenvector_map_eq_zero {A : End 𝕜 E} (hA : A.IsSymmetric)
    {μ : 𝕜} {v w : E} (hv : A.HasEigenvector μ v) (hw : ⟪v, w⟫ = 0) :
    ⟪v, A w⟫ = 0 := by
  rw [← hA, hv.apply_eq_smul, inner_smul_left, hw, mul_zero]

/-- Theorem: the orthogonal complement of a symmetric operator's invariant subspace
is invariant. -/
theorem orthogonal_mem_invtSubmodule_of_isSymmetric {A : End 𝕜 E} (hA : A.IsSymmetric)
    {W : Submodule 𝕜 E} (hW : W ∈ A.invtSubmodule) : Wᗮ ∈ A.invtSubmodule := by
  intro w hw v hv
  rw [← hA]
  exact hw (A v) (hW hv)

/-- Theorem: eigenvectors of a symmetric operator for distinct eigenvalues are perpendicular. -/
theorem inner_eq_zero_of_hasEigenvector_of_ne {A : End 𝕜 E} (hA : A.IsSymmetric)
    {μ ν : 𝕜} {v w : E} (hv : A.HasEigenvector μ v) (hw : A.HasEigenvector ν w)
    (hμν : μ ≠ ν) : ⟪v, w⟫ = 0 := by
  have h := hA v w
  rw [hv.apply_eq_smul, hw.apply_eq_smul, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_eq_of_hasEigenvector hA hv] at h
  by_contra hz
  exact hμν (mul_right_cancel₀ hz h)

variable [Module.Finite 𝕜 E]

/-- Lemma: if invariant orthogonal complements supply eigenvectors, successive
orthonormal eigenvectors extend to a spectral basis. -/
theorem exists_orthonormal_spectralBasis_of_invariant {A : End 𝕜 E}
    (horth : ∀ W : Submodule 𝕜 E, W ∈ A.invtSubmodule → Wᗮ ∈ A.invtSubmodule)
    (heigen : ∀ (W : Submodule 𝕜 E) (hW : W ∈ A.invtSubmodule) [Nontrivial W],
      ∃ (μ : 𝕜) (v : W),
        End.HasEigenvector (A.restrict (p := W) (q := W) (fun _ hx => hW hx)) μ v) :
    ∃ b : Basis (Fin (finrank 𝕜 E)) 𝕜 E, Orthonormal 𝕜 b ∧ IsSpectralBasis A b := by
  have extend (m : ℕ) (hm : m ≤ finrank 𝕜 E) :
      ∃ v : Fin m → E, Orthonormal 𝕜 v ∧ ∀ i, ∃ μ, A.HasEigenvector μ (v i) := by
    induction m with
    | zero =>
      exact ⟨Fin.elim0, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩

    | succ m ih =>
      obtain ⟨v, hv, he⟩ := ih (Nat.le_of_succ_le hm)
      let W := span 𝕜 (Set.range v)
      have hW : W ∈ A.invtSubmodule := by
        change W ≤ W.comap A
        apply span_le.mpr
        rintro _ ⟨i, rfl⟩
        obtain ⟨μ, hμ⟩ := he i
        change A (v i) ∈ W
        rw [hμ.apply_eq_smul]
        exact W.smul_mem μ (subset_span (Set.mem_range_self i))

      have hd : finrank 𝕜 W = m :=
        (Determinants.finrank_span_independent v hv.linearIndependent).trans (Fintype.card_fin m)
      have hpos : 0 < finrank 𝕜 Wᗮ := by
        have h := ScalarProductsAndOrthogonality.finrank_add_finrank_orthogonal W
        omega
      have hnontrivial : Nontrivial Wᗮ := Module.finrank_pos_iff.mp hpos
      obtain ⟨μ, w, hw⟩ := @heigen Wᗮ (horth W hW) hnontrivial

      have hw0 : (w : E) ≠ 0 := fun h => hw.2 (Subtype.ext h)
      have hwA : A (w : E) = μ • (w : E) :=
        congrArg (fun x : Wᗮ => (x : E)) hw.apply_eq_smul
      let a : 𝕜 := (‖(w : E)‖ : 𝕜)⁻¹
      let u : E := a • (w : E)
      have hu : ‖u‖ = 1 := by
        rw [show u = a • (w : E) from rfl, norm_smul, show a = _ from rfl,
          norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
      have huW : u ∈ Wᗮ := (Wᗮ).smul_mem a w.property
      have huA : A.HasEigenvector μ u := by
        apply hasEigenvector_iff.mpr
        refine ⟨?_, fun h => by rw [h, norm_zero] at hu; exact zero_ne_one hu⟩
        simp only [u, map_smul, hwA, smul_comm a μ]

      refine ⟨Fin.cons u v, ?_, ?_⟩
      · apply orthonormal_iff_ite.mpr
        intro i j
        refine Fin.cases ?_ (fun i => ?_) i
        · refine Fin.cases ?_ (fun j => ?_) j
          · simp [inner_self_eq_norm_sq_to_K, hu]
          · have h := huW (v j) (subset_span (Set.mem_range_self j))
            simpa [Ne.symm (Fin.succ_ne_zero j)] using (inner_eq_zero_symm.mp h : ⟪u, v j⟫ = 0)
        · refine Fin.cases ?_ (fun j => ?_) j
          · simpa using huW (v i) (subset_span (Set.mem_range_self i))
          · simpa using orthonormal_iff_ite.mp hv i j
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · exact ⟨μ, huA⟩
        · exact he i

  obtain ⟨v, hv, he⟩ := extend (finrank 𝕜 E) le_rfl
  have hf := VectorSpaces.independent_card_finrank_is_basis
    hv.linearIndependent (Fintype.card_fin _)
  obtain ⟨b, hb⟩ := (VectorSpaces.finiteBasis_iff v).mp hf
  refine ⟨b, ?_, ?_⟩
  · rw [hb]
    exact hv
  · intro i
    rw [congrFun hb]
    exact he i

/-- Theorem: a real symmetric operator has an orthonormal spectral basis. -/
theorem exists_orthonormal_spectralBasis_symmetric {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Module.Finite ℝ V] {A : End ℝ V} (hA : A.IsSymmetric) :
    ∃ b : Basis (Fin (finrank ℝ V)) ℝ V, Orthonormal ℝ b ∧ IsSpectralBasis A b := by
  apply exists_orthonormal_spectralBasis_of_invariant
    (fun _ hW => orthogonal_mem_invtSubmodule_of_isSymmetric hA hW)
  intro W hW _
  apply exists_eigenvector_symmetric
  intro v w
  exact hA (v : V) (w : V)

/-- Theorem: a complex Hermitian operator has an orthonormal spectral basis. -/
theorem exists_orthonormal_spectralBasis_hermitian {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [Module.Finite ℂ V] {A : End ℂ V} (hA : A.IsSymmetric) :
    ∃ b : Basis (Fin (finrank ℂ V)) ℂ V, Orthonormal ℂ b ∧ IsSpectralBasis A b := by
  apply exists_orthonormal_spectralBasis_of_invariant
    (fun _ hW => orthogonal_mem_invtSubmodule_of_isSymmetric hA hW)
  intro W hW _
  exact exists_eigenvector_complex (A.restrict (p := W) (q := W) (fun _ hx => hW hx))

end LinearAlgebra.EigenvectorsAndEigenvalues
