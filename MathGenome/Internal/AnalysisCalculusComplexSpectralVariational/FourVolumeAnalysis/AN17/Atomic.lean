import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Atomic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open MeasureTheory Set Metric Function Filter Topology
open scoped ENNReal
namespace FourVolumeAnalysis.AN17
theorem smallPieces :
  ∀ {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ],
    let D := {x : X | 0 < μ {x}}
    D.Countable ∧ ∀ δ : ℝ, 0 < δ →
      (∃ r : ℝ, 0 < r ∧ ∀ x : X, μ.real (ball x r ∩ Dᶜ) ≤ δ) ∧
      ∃ (n : ℕ) (P : Fin n → Set X), Pairwise (Disjoint on P) ∧
        (⋃ i, P i) = Dᶜ ∧ ∀ i, MeasurableSet (P i) ∧ μ.real (P i) ≤ δ := by
  intro X _ _ _ _ μ _
  let D := {x : X | 0 < μ {x}}
  have hD : D.Countable := Measure.countable_meas_level_set_pos (μ := μ) measurable_id
  refine ⟨hD, ?_⟩
  intro δ hδ
  let σ := μ.restrict Dᶜ
  have hz (x : X) : σ {x} = 0 := by
    rw [show σ = μ.restrict Dᶜ from rfl, Measure.restrict_apply (measurableSet_singleton _)]
    by_cases hx : x ∈ D
    · simp [hx]
    · exact measure_mono_null inter_subset_left (nonpos_iff_eq_zero.mp (le_of_not_gt hx))
  have ho (x : X) := Set.exists_isOpen_lt_of_lt (μ := σ) {x} (ENNReal.ofReal δ)
    (by rw [hz]; exact ENNReal.ofReal_pos.mpr hδ)
  choose U hU op mU using ho
  obtain ⟨r, hr, hrU⟩ := lebesgue_number_lemma_of_metric isCompact_univ op
    (fun x _ => mem_iUnion.mpr ⟨x, hU x (mem_singleton x)⟩)
  have hb (x : X) : μ.real (ball x r ∩ Dᶜ) ≤ δ := by
    obtain ⟨i, hi⟩ := hrU x (mem_univ _)
    rw [measureReal_def, ← Measure.restrict_apply isOpen_ball.measurableSet]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono hi).trans (mU i).le)).trans_eq (ENNReal.toReal_ofReal hδ.le)
  refine ⟨⟨r, hr, hb⟩, ?_⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X => ball x r)
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self hr⟩)
  let e := (Fintype.equivFin t).symm
  let B := fun i => ball (e i).val r ∩ Dᶜ
  have hm (i) : MeasurableSet (B i) := isOpen_ball.measurableSet.inter hD.measurableSet.compl
  refine ⟨_, disjointed B, disjoint_disjointed _, ?_, fun i => ⟨?_, ?_⟩⟩
  · rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun i => inter_subset_right) ?_
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
    exact mem_iUnion.mpr ⟨i, by simp only [B, hi]; exact ⟨hxy, hx⟩⟩
  · rw [disjointed_apply, Finset.sup_eq_iSup]
    exact (hm i).diff (MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ => hm j)
  · exact (measureReal_mono (disjointed_subset B i)).trans (hb _)

private theorem diffuse_zero {X : Type} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (S q : ℝ) (hS : 0 < S) (hq : 2 < q)
    (h : ∀ F : Set X, MeasurableSet F → ν.real F ≤ S ^ (-q / 2) * μ.real F ^ (q / 2)) :
    ν {x : X | 0 < μ {x}}ᶜ = 0 := by
  let D := {x : X | 0 < μ {x}}
  have hp : 0 < q / 2 - 1 := by linarith
  let C := S ^ (-q / 2)
  have hc : 0 ≤ C := Real.rpow_nonneg hS.le _
  have bound (δ : ℝ) (hδ : 0 < δ) : ν.real Dᶜ ≤ C * δ ^ (q / 2 - 1) * μ.real Dᶜ := by
    obtain ⟨n, P, hd, hP, hm⟩ := ((smallPieces μ).2 δ hδ).2
    rw [← hP, measureReal_iUnion_fintype hd (fun i => (hm i).1),
      measureReal_iUnion_fintype hd (fun i => (hm i).1), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (h _ (hm i).1).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc
    have he : μ.real (P i) ^ (q / 2) = μ.real (P i) ^ (q / 2 - 1) * μ.real (P i) := by
      by_cases hz : μ.real (P i) = 0
      · rw [hz, Real.zero_rpow (by linarith : q / 2 ≠ 0), mul_zero]
      · rw [← Real.rpow_add_one hz, sub_add_cancel]
    rw [he]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow measureReal_nonneg (hm i).2 hp.le) measureReal_nonneg
  have cont : Continuous (fun δ : ℝ => C * δ ^ (q / 2 - 1) * μ.real Dᶜ) :=
    (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hp.le))).mul continuous_const
  have lim := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hz := ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun δ hδ => bound δ hδ)
  simp only [Real.zero_rpow hp.ne', mul_zero, zero_mul] at hz
  exact (measureReal_eq_zero_iff).mp (le_antisymm hz measureReal_nonneg)

theorem atomicDefect :
  ∀ {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (S q : ℝ), 0 < S → 2 < q →
    (∀ F : Set X, MeasurableSet F → ν.real F ≤ S ^ (-q / 2) * μ.real F ^ (q / 2)) →
    ∃ A : Set X, A.Countable ∧
      (∀ x ∈ A, 0 < ν.real {x} ∧ S * ν.real {x} ^ (2 / q) ≤ μ.real {x}) ∧
      ν = Measure.sum (fun x : A => ν {x.val} • Measure.dirac x.val) := by
  intro X _ _ _ _ μ ν _ _ S q hS hq h
  let D := {x : X | 0 < μ {x}}
  let A := {x : X | 0 < ν {x}}
  have hA : A.Countable := Measure.countable_meas_level_set_pos (μ := ν) measurable_id
  refine ⟨A, hA, ?_, ?_⟩
  · intro x hx
    have hν : 0 < ν {x} := hx
    refine ⟨ENNReal.toReal_pos hν.ne' (measure_ne_top _ _), ?_⟩
    have hq' : 0 < q := by linarith
    have hi := Real.rpow_le_rpow measureReal_nonneg (h {x} (measurableSet_singleton x))
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hq'.le)
    rw [Real.mul_rpow (Real.rpow_nonneg hS.le _) (Real.rpow_nonneg measureReal_nonneg _),
      ← Real.rpow_mul hS.le, ← Real.rpow_mul measureReal_nonneg,
      show -q / 2 * (2 / q) = -1 by field_simp,
      show q / 2 * (2 / q) = 1 by field_simp, Real.rpow_neg_one, Real.rpow_one] at hi
    exact (mul_le_mul_of_nonneg_left hi hS.le).trans_eq (mul_inv_cancel_left₀ hS.ne' _)
  · have hdiff : ν (D \ A) = 0 :=
      (measure_null_iff_singleton ((smallPieces μ).1.mono sdiff_subset : (D \ A).Countable)).mpr
        (fun x hx => nonpos_iff_eq_zero.mp (le_of_not_gt hx.2))
    have hae : ∀ᵐ x ∂ν, x ∈ A := by
      rw [ae_iff]
      refine measure_mono_null ?_ (measure_union_null (diffuse_zero μ ν S q hS hq h) hdiff)
      intro x hx
      by_cases hd : x ∈ D
      · exact Or.inr ⟨hd, hx⟩
      · exact Or.inl hd
    let _ := hA.to_subtype
    have hu : (⋃ x : A, ({x.val} : Set X)) = A := by
      ext x
      simp
    have hd : Pairwise (Disjoint on fun x : A => ({x.val} : Set X)) :=
      fun _ _ hne => disjoint_singleton.mpr (fun he => hne (Subtype.ext he))
    calc
      ν = ν.restrict A := (Measure.restrict_eq_self_of_ae_mem hae).symm
      _ = ν.restrict (⋃ x : A, ({x.val} : Set X)) := congrArg ν.restrict hu.symm
      _ = _ := by
        rw [Measure.restrict_iUnion hd (fun x => measurableSet_singleton _)]
        simp only [Measure.restrict_singleton]

end FourVolumeAnalysis.AN17
