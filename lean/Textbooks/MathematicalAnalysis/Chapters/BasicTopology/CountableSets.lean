module

public import Mathlib.Data.Set.Countable

import Textbooks.MathematicalAnalysis.Chapters.TheRealAndComplexNumberSystems.OrderedSets
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

public section

namespace MathematicalAnalysis.BasicTopology

open Set Function
open MathematicalAnalysis.TheRealAndComplexNumberSystems

variable {X : Type*}

/-- Definition: the range is the image of the entire domain. -/
theorem range_eq_image {Y : Type*} (f : X → Y) : range f = f '' univ := by
  ext y
  simp only [mem_range, mem_image, mem_univ, true_and]

/-- Proposition: a bijection is injective and has the entire codomain as its range. -/
theorem bijective_iff {Y : Type*} (f : X → Y) :
    Bijective f ↔ Injective f ∧ range f = univ := by
  constructor

  · rintro ⟨hi, hs⟩
    exact ⟨hi, eq_univ_of_forall hs⟩

  · rintro ⟨hi, hr⟩
    refine ⟨hi, ?_⟩
    intro y
    change y ∈ range f
    rw [hr]
    exact mem_univ y

/-- Proposition: admitting a bijection is an equivalence relation on sets. -/
theorem equinumerous_equivalence :
    Equivalence (fun A B : Set X => Nonempty (A ≃ B)) where
  refl A := ⟨Equiv.refl A⟩
  symm := fun ⟨e⟩ => ⟨e.symm⟩
  trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩

/-- Proposition: even indices encode nonnegative integers and odd indices encode negatives. -/
theorem int_equiv_nat : Nonempty (ℤ ≃ ℕ) := by
  let f : ℤ → ℕ
    | .ofNat n => 2 * n
    | .negSucc n => 2 * n + 1

  have hinj : Injective f := by
    intro a b h
    cases a <;> cases b <;> dsimp [f] at h

    · congr 1
      omega

    · omega
    · omega

    · congr 1
      omega

  have hsurj : Surjective f := by
    intro n
    by_cases h : n % 2 = 0

    · refine ⟨Int.ofNat (n / 2), ?_⟩
      change 2 * (n / 2) = n
      omega

    · refine ⟨Int.negSucc (n / 2), ?_⟩
      change 2 * (n / 2) + 1 = n
      omega

  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩⟩

private theorem least_code_above [Infinite X] (f : X → ℕ) (hf : Injective f) (k : ℕ) :
    ∃ x, k ≤ f x ∧ ∀ y, k ≤ f y → f x ≤ f y := by
  let S := {n : ℕ | k ≤ n ∧ n ∈ range f}

  have hne : S.Nonempty := by
    by_contra h

    have hlt : ∀ x, f x < k := by
      intro x
      exact lt_of_not_ge (fun hx => h ⟨f x, hx, mem_range_self x⟩)

    let g : X → Fin k := fun x => ⟨f x, hlt x⟩
    have hg : Injective g := fun _ _ he => hf (congrArg Fin.val he)
    exact Infinite.not_finite (Finite.of_injective g hg)

  obtain ⟨_, ⟨hk, x, rfl⟩, hmin⟩ := exists_least_nat S hne
  exact ⟨x, hk, fun y hy => hmin (show f y ∈ S from ⟨hy, mem_range_self y⟩)⟩

/-- Theorem: an infinite, at most countable type can be enumerated without repetition. -/
theorem equiv_nat_of_infinite [Infinite X] (h : Countable X) : Nonempty (X ≃ ℕ) := by
  obtain ⟨f, hf⟩ := h.exists_injective_nat'
  choose next hnext hmin using least_code_above f hf

  let u : ℕ → X := Nat.rec (next 0) (fun _ x => next (f x + 1))

  have hmono : StrictMono (f ∘ u) := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact hnext (f (u n) + 1)

  have hinj : Injective u := fun _ _ he => hmono.injective (congrArg f he)

  have hsurj : Surjective u := by
    intro x

    let S := {n : ℕ | f x ≤ f (u n)}
    have hne : S.Nonempty := ⟨f x, hmono.id_le (f x)⟩

    obtain ⟨n, hn, hleast⟩ := exists_least_nat S hne

    refine ⟨n, hf (le_antisymm ?_ hn)⟩
    cases n with
    | zero => exact hmin 0 x (Nat.zero_le _)
    | succ n =>
      have hprev : f (u n) < f x := by
        by_contra! he
        exact (Nat.lt_succ_self n).not_ge (hleast (show n ∈ S from he))

      exact hmin (f (u n) + 1) x hprev

  exact ⟨(Equiv.ofBijective u ⟨hinj, hsurj⟩).symm⟩

/-- Theorem: countability allows finite sets as well as enumerations by the naturals. -/
theorem countable_iff_finite_or_equiv_nat :
    Countable X ↔ Finite X ∨ Nonempty (X ≃ ℕ) := by
  constructor

  · intro h
    by_cases hf : Finite X

    · exact Or.inl hf

    · have : Infinite X := ⟨hf⟩
      exact Or.inr (equiv_nat_of_infinite h)

  · rintro (hf | he)

    · obtain ⟨n, ⟨e⟩⟩ := finite_iff_exists_equiv_fin.mp hf
      exact ⟨⟨Fin.val ∘ e, Fin.val_injective.comp e.injective⟩⟩

    · obtain ⟨e⟩ := he
      exact ⟨⟨e, e.injective⟩⟩

/-- Theorem: every infinite subset of an at most countable type is countably infinite. -/
theorem infinite_subset_equiv_nat (h : Countable X) (S : Set X) (hS : S.Infinite) :
    Nonempty (S ≃ ℕ) := by
  obtain ⟨f, hf⟩ := h.exists_injective_nat'
  have : Infinite S := infinite_coe_iff.mpr hS

  exact equiv_nat_of_infinite ⟨⟨f ∘ Subtype.val, hf.comp Subtype.val_injective⟩⟩

private def pairCode (m n : ℕ) := (m + n) ^ 2 + m

private theorem pairCode_lt {a b c d : ℕ} (h : a + b < c + d) :
    pairCode a b < pairCode c d := by
  have hsq := Nat.pow_le_pow_left (show a + b + 1 ≤ c + d from h) 2

  unfold pairCode
  nlinarith

private theorem pairCode_injective {a b c d : ℕ} (h : pairCode a b = pairCode c d) :
    a = c ∧ b = d := by
  have he : a + b = c + d := by
    rcases lt_trichotomy (a + b) (c + d) with hlt | he | hgt

    · exact ((pairCode_lt hlt).ne h).elim
    · exact he
    · exact ((pairCode_lt hgt).ne h.symm).elim

  unfold pairCode at h
  rw [he] at h
  omega

/-- Theorem: a countable union of at most countable sets is at most countable. -/
theorem countable_union {ι : Type*} (hι : Countable ι) (S : ι → Set X)
    (hS : ∀ i, (S i).Countable) : (⋃ i, S i).Countable := by
  obtain ⟨g, hg⟩ := hι.exists_injective_nat'
  choose f hf using fun i => (hS i).exists_injective_nat'
  choose i hi using fun x : ↥(⋃ j, S j) => mem_iUnion.mp x.property

  have agree : ∀ (j k : ι) (x : S j) (y : S k),
      j = k → f j x = f k y → x.val = y.val := by
    rintro j _ x y rfl he
    exact congrArg Subtype.val (hf j he)

  refine ⟨⟨fun x => pairCode (g (i x)) (f (i x) ⟨x.val, hi x⟩), ?_⟩⟩
  intro x y he

  obtain ⟨h₁, h₂⟩ := pairCode_injective he

  exact Subtype.ext (agree _ _ _ _ (hg h₁) h₂)

/-- Theorem: finite products of at most countable types are at most countable. -/
theorem countable_product {n : ℕ} (A : Fin n → Type*) (h : ∀ i, Countable (A i)) :
    Countable (∀ i, A i) := by
  induction n with
  | zero =>
    refine ⟨⟨fun _ => 0, ?_⟩⟩
    intro x y _
    funext i
    exact Fin.elim0 i

  | succ n ih =>
    obtain ⟨f, hf⟩ := (h 0).exists_injective_nat'
    obtain ⟨g, hg⟩ := (ih (fun i => A i.succ) (fun i => h i.succ)).exists_injective_nat'

    refine ⟨⟨fun x => pairCode (f (x 0)) (g (fun i => x i.succ)), ?_⟩⟩
    intro x y he

    obtain ⟨h₁, h₂⟩ := pairCode_injective he

    funext i
    cases i using Fin.cases with
    | zero => exact hf h₁
    | succ j => exact congrFun (hg h₂) j

/-- Corollary: a sequence of countably infinite sets has a countably infinite union. -/
theorem union_equiv_nat (S : ℕ → Set X) (h : ∀ n, Nonempty (S n ≃ ℕ)) :
    Nonempty (↥(⋃ n, S n) ≃ ℕ) := by
  let e : ∀ n, S n ≃ ℕ := fun n => Classical.choice (h n)
  let g : ℕ → ↥(⋃ n, S n) := fun k =>
    ⟨((e 0).symm k).val, mem_iUnion.mpr ⟨0, ((e 0).symm k).property⟩⟩

  have hg : Injective g := by
    intro m n he
    apply (e 0).symm.injective
    exact Subtype.ext (congrArg (fun z : ↥(⋃ n, S n) => z.val) he)

  have : Infinite ↥(⋃ n, S n) := Infinite.of_injective g hg
  exact equiv_nat_of_infinite (countable_union ⟨⟨id, injective_id⟩⟩ S
    (fun n => ⟨⟨e n, (e n).injective⟩⟩))

/-- Corollary: positive finite powers of a countably infinite type are countably infinite. -/
theorem tuples_equiv_nat (e : X ≃ ℕ) {n : ℕ} (hn : 0 < n) :
    Nonempty ((Fin n → X) ≃ ℕ) := by
  let f : ℕ → Fin n → X := fun k _ => e.symm k
  have hf : Injective f := fun _ _ he => e.symm.injective (congrFun he ⟨0, hn⟩)

  have : Infinite (Fin n → X) := Infinite.of_injective f hf
  exact equiv_nat_of_infinite (countable_product (fun _ : Fin n => X)
    (fun _ => ⟨⟨e, e.injective⟩⟩))

/-- Theorem: binary sequences are uncountable. -/
theorem binary_sequences_uncountable : Uncountable (ℕ → Bool) := by
  refine ⟨fun h => ?_⟩
  obtain ⟨f, hf⟩ := h.exists_injective_nat'

  let d := fun n => !(invFun f n n)
  have he := congrFun (leftInverse_invFun hf d) (f d)
  change invFun f (f d) (f d) = !(invFun f (f d) (f d)) at he
  cases hbit : invFun f (f d) (f d) <;> simp [hbit] at he

end MathematicalAnalysis.BasicTopology
