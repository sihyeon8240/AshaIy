module

public import Textbooks.LinearAlgebra.Chapters.VectorSpaces.Dimension

public section

namespace LinearAlgebra.VectorSpaces

open scoped BigOperators

variable {K U W : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W]

/-- Definition: place each basis vector in its own component of a product. -/
def productFamily {ι κ : Type*} (u : ι → U) (w : κ → W) : ι ⊕ κ → U × W :=
  Sum.elim (fun i => (u i, 0)) (fun j => (0, w j))

/-- Lemma: a product combination splits into two component combinations. -/
theorem combination_product {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → U) (w : κ → W) (a : ι ⊕ κ → K) :
    linearCombination (productFamily u w) a =
      (linearCombination u (a ∘ Sum.inl), linearCombination w (a ∘ Sum.inr)) := by
  ext <;> simp [linearCombination, productFamily, Fintype.sum_sum_type, Prod.fst_sum, Prod.snd_sum]

/-- Theorem: bases of the factors give a basis of the direct product. -/
theorem product_is_basis {ι κ : Type*} [Fintype ι] [Fintype κ]
    {u : ι → U} {w : κ → W} (hu : IsFiniteBasis (K := K) u)
    (hw : IsFiniteBasis (K := K) w) : IsFiniteBasis (K := K) (productFamily u w) := by
  refine ⟨Fintype.linearIndependent_iff.mpr ?_, ?_⟩

  · intro a ha i
    change linearCombination (productFamily u w) a = 0 at ha
    rw [combination_product] at ha
    cases i with
    | inl i => exact Fintype.linearIndependent_iff.mp hu.1 _ (congrArg Prod.fst ha) i
    | inr i => exact Fintype.linearIndependent_iff.mp hw.1 _ (congrArg Prod.snd ha) i
  · rintro ⟨x, y⟩

    obtain ⟨a, ha⟩ := hu.2 x
    obtain ⟨b, hb⟩ := hw.2 y

    refine ⟨Sum.elim a b, ?_⟩
    rw [combination_product]
    exact Prod.ext ha hb

/-- Theorem: the dimension of a product is the sum of the dimensions. -/
theorem finrank_product [Module.Finite K U] [Module.Finite K W] :
    Module.finrank K (U × W) = Module.finrank K U + Module.finrank K W := by
  obtain ⟨s, hs⟩ := hasFiniteBasis_iff_finite.mpr (inferInstance : Module.Finite K U)
  obtain ⟨t, ht⟩ := hasFiniteBasis_iff_finite.mpr (inferInstance : Module.Finite K W)

  have hu : IsFiniteBasis (K := K) (fun x : s => (x : U)) :=
    isFiniteBasis_coe_of_isBasisOf hs

  have hw : IsFiniteBasis (K := K) (fun x : t => (x : W)) :=
    isFiniteBasis_coe_of_isBasisOf ht

  obtain ⟨b, _⟩ := (finiteBasis_iff _).mp (product_is_basis hu hw)

  rw [Module.finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
    finrank_eq_card_of_basis hs,
    finrank_eq_card_of_basis ht]

/-- Definition: split a coordinate tuple into two consecutive blocks. -/
def coordinateProductEquiv (r s : ℕ) :
    CoordinateSpace K (r + s) ≃ₗ[K] CoordinateSpace K r × CoordinateSpace K s where
  toFun x := (fun i => x (Fin.castAdd s i), fun j => x (Fin.natAdd r j))
  invFun p := Fin.append p.1 p.2
  left_inv x := by
    ext i
    exact Fin.addCases (fun j => by simp) (fun j => by simp) i
  right_inv p := by
    ext <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end LinearAlgebra.VectorSpaces
