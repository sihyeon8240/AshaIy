module

public import Textbooks.MathematicalAnalysis.Chapters.BasicTopology.CompactSets

import Textbooks.MathematicalAnalysis.Chapters.BasicTopology.CountableSets
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

public section

namespace MathematicalAnalysis.BasicTopology

open Set Metric

variable {X : Type*} [MetricSpace X] {E : Set X}

private theorem smaller_ball (h : E ⊆ derivedSet E) (x p : E) (r : ℝ) (hr : 0 < r) :
    ∃ y : E, ∃ s > 0, closedBall y.val s ⊆ closedBall x.val r ∧
      p.val ∉ closedBall y.val s := by
  have hex : ∃ y : E, dist y.val x.val < r ∧ y.val ≠ p.val := by
    by_cases he : x.val = p.val

    · obtain ⟨y, hy, hne, hd⟩ := (mem_derivedSet_iff E x.val).mp (h x.property) r hr
      exact ⟨⟨y, hy⟩, hd, he ▸ hne⟩

    · exact ⟨x, by simpa only [dist_self] using hr, he⟩

  obtain ⟨y, hy, hne⟩ := hex
  let d := min (r - dist y.val x.val) (dist p.val y.val)
  have hd : 0 < d := lt_min (sub_pos.mpr hy) (dist_pos.mpr (Ne.symm hne))

  refine ⟨y, d / 2, half_pos hd, ?_, ?_⟩

  · intro z hz
    rw [mem_closedBall] at hz ⊢

    have hgap := (half_lt_self hd).trans_le (min_le_left _ _)
    linarith [dist_triangle z y.val x.val]

  · exact not_le.mpr ((half_lt_self hd).trans_le (min_le_right _ _))

private theorem perfect_uncountable_of_compact_balls
    (hc : ∀ (x : X) (r : ℝ), 0 < r → IsCompact (closedBall x r))
    (hne : E.Nonempty) (hE : Perfect E) : ¬ E.Countable := by
  classical

  intro hcount

  obtain ⟨x, hx⟩ := hne
  obtain ⟨hclosed, hlimit⟩ := (perfect_iff_closed_and_limit_points E).mp hE

  have hinf : E.Infinite :=
    (limit_point_infinite E x (hlimit hx) 1 zero_lt_one).mono inter_subset_left
  have : Infinite E := infinite_coe_iff.mpr hinf

  obtain ⟨e⟩ := equiv_nat_of_infinite hcount

  let B := E × {r : ℝ // 0 < r}
  let K : B → Set X := fun b => E ∩ closedBall b.1.val b.2.val

  have hstep : ∀ n : ℕ, ∀ b : B, ∃ c : B, K c ⊆ K b ∧ (e.symm n).val ∉ K c := by
    intro n b

    obtain ⟨y, s, hs, hsub, hout⟩ := smaller_ball hlimit b.1 (e.symm n) b.2.val b.2.property
    exact ⟨(y, ⟨s, hs⟩), inter_subset_inter_right E hsub, fun h => hout h.2⟩

  choose next hsub hout using hstep
  let b : ℕ → B := Nat.rec (⟨⟨x, hx⟩, ⟨1, zero_lt_one⟩⟩ : B) next
  have hmono : Antitone (fun n => K (b n)) :=
    antitone_nat_of_succ_le (fun n => hsub n (b n))

  have hK : ∀ n, IsCompact (K (b n)) := by
    intro n

    have hball := hc (b n).1.val (b n).2.val (b n).2.property
    have hcl := compact_closed _ hball

    apply closed_subset_compact _ _ hball _ inter_subset_right
    rw [inter_eq_iInter]
    apply closed_intersection
    intro i
    cases i with
    | false => exact hcl
    | true => exact hclosed

  have hfinite : ∀ s : Finset ℕ, (⋂ n ∈ s, K (b n)).Nonempty := by
    intro s

    let m := ∑ n ∈ s, n
    have hm : (b m).1.val ∈ K (b m) :=
      ⟨(b m).1.property, mem_closedBall_self (b m).2.property.le⟩

    refine ⟨_, mem_iInter.mpr (fun n => mem_iInter.mpr (fun hn => hmono ?_ hm))⟩
    exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hn

  obtain ⟨p, hp⟩ := compact_finite_intersection (fun n => K (b n)) hK hfinite
  let z : E := ⟨p, (mem_iInter.mp hp 0).1⟩

  apply hout (e z) (b (e z))
  rw [e.symm_apply_apply]
  exact mem_iInter.mp hp (e z + 1)

/-- Theorem: every nonempty perfect subset of Euclidean space is uncountable. -/
theorem perfect_uncountable {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hne : S.Nonempty) (hS : Perfect S) : ¬ S.Countable := by
  refine perfect_uncountable_of_compact_balls ?_ hne hS
  intro x r hr
  apply (heine_borel n _).mpr
  constructor

  · apply isOpen_compl_iff.mp
    apply Metric.isOpen_iff.mpr
    intro y hy

    have hdist : r < dist y x := lt_of_not_ge hy

    refine ⟨dist y x - r, sub_pos.mpr hdist, ?_⟩
    intro z hz hzx
    rw [mem_ball, dist_comm] at hz
    rw [mem_closedBall] at hzx
    linarith [dist_triangle y z x]

  · apply (isBounded_iff _).mpr
    intro _
    exact ⟨x, r + 1, by linarith, fun _ hz => (mem_closedBall.mp hz).trans_lt (by linarith)⟩

/-- Theorem: the real line is uncountable. -/
theorem real_uncountable : Uncountable ℝ := by
  have hc : ∀ x r : ℝ, 0 < r → IsCompact (closedBall x r) := by
    intro x r hr

    have heq : closedBall x r = Icc (x - r) (x + r) := by
      ext y
      rw [mem_closedBall, Real.dist_eq, abs_le, mem_Icc]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

    rw [heq]
    exact interval_compact _ _ (by linarith)

  have hp : Perfect (univ : Set ℝ) := by
    refine (perfect_iff_closed_and_limit_points _).mpr ⟨isClosed_univ, ?_⟩
    intro x _
    apply (mem_derivedSet_iff _ x).mpr
    intro r hr

    refine ⟨x + r / 2, mem_univ _, by linarith, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

  refine ⟨fun h => perfect_uncountable_of_compact_balls hc univ_nonempty hp ?_⟩
  obtain ⟨f, hf⟩ := h.exists_injective_nat'
  exact ⟨⟨f ∘ Subtype.val, hf.comp Subtype.val_injective⟩⟩

end MathematicalAnalysis.BasicTopology
