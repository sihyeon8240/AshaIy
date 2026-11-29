module

public import Textbooks.LinearAlgebra.Chapters.EigenvectorsAndEigenvalues.SpectralBasis
public import Textbooks.LinearAlgebra.Chapters.SymmetricHermitianAndUnitaryOperators.Unitary

public section

namespace LinearAlgebra.EigenvectorsAndEigenvalues

open Module Submodule
open SymmetricHermitianAndUnitaryOperators

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [Module.Finite 𝕜 E]

/-- Lemma: a unitary operator preserves the orthogonal complement of an invariant subspace. -/
theorem orthogonal_mem_invtSubmodule_of_isUnitary {U : End 𝕜 E} (hU : IsUnitary U)
    {W : Submodule 𝕜 E} (hW : W ∈ U.invtSubmodule) : Wᗮ ∈ U.invtSubmodule := by
  let L : End 𝕜 W := U.restrict (fun _ hx => hW hx)
  have hL : Function.Injective L := by
    intro v w h
    exact Subtype.ext (hU.injective (congrArg Subtype.val h))
  have hs := (LinearMappings.bijective_of_injective_of_finrank_eq L rfl hL).2

  intro v hv w hw
  obtain ⟨u, hu⟩ := hs (⟨w, hw⟩ : W)
  have hw' : U (u : E) = w := congrArg Subtype.val hu
  rw [← hw']
  exact hU.inner_eq_zero (hv (u : E) u.property)

/-- Theorem: a complex unitary operator has an orthonormal spectral basis. -/
theorem exists_orthonormal_spectralBasis_unitary {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [Module.Finite ℂ V] {U : End ℂ V} (hU : IsUnitary U) :
    ∃ b : Basis (Fin (finrank ℂ V)) ℂ V, Orthonormal ℂ b ∧ IsSpectralBasis U b := by
  apply exists_orthonormal_spectralBasis_of_invariant
    (fun _ hW => orthogonal_mem_invtSubmodule_of_isUnitary hU hW)
  intro W hW _
  exact exists_eigenvector_complex (U.restrict (p := W) (q := W) (fun _ hx => hW hx))

end LinearAlgebra.EigenvectorsAndEigenvalues
