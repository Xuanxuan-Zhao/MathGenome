import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.AccumulationRecurs
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Lebesgue
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NonreturnRecovery
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M132

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.M132 (ChartHypotheses Charts StretchHypotheses)
open Specs.YeChenExp.NonreturnRecovery (IsNonreturnChart)

private theorem positive_compact_accumulation_set
    (c : Parameter) (μ : ℂ → ℂ) (E : Set ℂ)
    (hμ : InvariantLineFieldOn (f c) (J c) μ)
    (hE : NullMeasurableSet E planeArea) (hpos : 0 < planeArea E)
    (hpoints : ∀ x ∈ E, ‖μ x‖ = 1 ∧
      MapClusterPt (0 : ℂ) atTop (fun j : ℕ => (f c)^[j] x)) :
    ∃ (F : Set ℂ) (R ε : ℝ), IsCompact F ∧ 0 < planeArea F ∧
      F ⊆ J c ∩ disk 0 R ∧ 0 < ε ∧
      ∀ x ∈ F, ε ≤ ‖x‖ ∧ IsLebesguePoint μ x ∧ ‖μ x‖ = 1 ∧
        MapClusterPt (0 : ℂ) atTop (fun j : ℕ => (f c)^[j] x) := by
  classical
  obtain ⟨hmeas, S, hSJ, _, _, hnorm⟩ := hμ.1
  have hle : ∀ᵐ x ∂planeArea, ‖μ x‖ ≤ ‖(1 : ℂ)‖ := by
    filter_upwards [hnorm] with x hx
    rw [hx]
    by_cases h : x ∈ S <;> simp [h]
  have hloc : LocallyIntegrable μ planeArea :=
    (locallyIntegrable_const (μ := planeArea) (1 : ℂ)).mono hmeas.aestronglyMeasurable hle
  have hleb : ∀ᵐ x ∂planeArea, IsLebesguePoint μ x := by
    filter_upwards [ae_lebesgue_point μ hloc] with x hx
    exact ⟨⟨1, zero_lt_one,
      (hloc.integrableOn_isCompact (isCompact_closedBall x 1)).mono_set
        Metric.ball_subset_closedBall⟩, hx⟩
  have hne : ∀ᵐ x ∂planeArea, x ≠ (0 : ℂ) := by
    rw [ae_iff]
    simp
  have hgood : ∀ᵐ x ∂planeArea.restrict E, x ∈ J c ∧ x ≠ 0 ∧ IsLebesguePoint μ x := by
    filter_upwards [ae_restrict_mem₀ hE, ae_restrict_of_ae hnorm, ae_restrict_of_ae hne,
      ae_restrict_of_ae hleb] with x hx hxnorm hxne hxleb
    refine ⟨hSJ ?_, hxne, hxleb⟩
    by_contra h
    simp [h, (hpoints x hx).1] at hxnorm
  obtain ⟨F, hFE, hFc, hFb, hFp, hFg⟩ :=
    exists_positive_compact_subset E _ hE hpos hgood
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ)).mp hFb
  have h0 : (0 : ℂ) ∈ Fᶜ := fun hz => (hFg 0 hz).2.1 rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hFc.isClosed.isOpen_compl 0 h0
  refine ⟨F, R, ε, hFc, hFp, fun x hx => ⟨(hFg x hx).1, hR hx⟩, hε, ?_⟩
  intro x hx
  refine ⟨le_of_not_gt ?_, (hFg x hx).2.2, hpoints x (hFE hx)⟩
  intro h
  exact (hball (by simpa only [Metric.mem_ball, dist_zero_right] using h)) hx

private theorem nonreturn_source_area_zero
    (c : Parameter) (μ : ℂ → ℂ) (F : Set ℂ) (R ε δ : ℝ)
    (hμ : InvariantLineFieldOn (f c) (J c) μ)
    (hF : MeasurableSet F) (hsub : F ⊆ J c ∩ disk 0 R)
    (hε : 0 < ε) (hδ : 0 < δ) (horbit : ∀ j : ℕ, 0 < j → δ ≤ ‖a c j‖)
    (hpoints : ∀ x ∈ F, ε ≤ ‖x‖ ∧ IsLebesguePoint μ x ∧ ‖μ x‖ = 1 ∧
      MapClusterPt (0 : ℂ) atTop (fun j : ℕ => (f c)^[j] x)) :
    planeArea F = 0 := by
  obtain ⟨K, C, hC, hlimits⟩ := exists_nonreturn_charts c δ R F hδ horbit hF
    (hsub.trans inter_subset_right) ⟨ε, hε, fun x hx => (hpoints x hx).1⟩
    (fun x hx => (hpoints x hx).2.2.2)
  apply horizontal_stretch_null c R μ F 1
  intro L
  let N := max L 1 + 1
  have hLN : L < N := (le_max_left L 1).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hN : 1 < N := (le_max_right L 1).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  obtain ⟨K', hrec⟩ := nonreturn_stretch_recovery N hN
  let M := max K K'
  let P : Charts c F := fun n => C (n + M)
  have hscale (n : ℕ) : K ≤ n + M := (le_max_left K K').trans (Nat.le_add_left M n)
  have hchart (n : ℕ) (x : F) : IsNonreturnChart δ (n + M) (P n x) :=
    (hC _ (hscale n)).2.2 x
  have htop (n : ℕ) (x : F) : (P n x).S = ∞ := (hchart n x).1
  have hinj (n : ℕ) : Injective (fun x : F => (P n x).P (-(N : ℂ))) :=
    (hrec _ ((le_max_right K K').trans (Nat.le_add_left M n)) c δ F (P n) (hchart n)).2
  refine ⟨N, hLN, P, fun _ => F, ?_, ?_⟩
  · refine
      { invariant := hμ
        measurableSet := hF.nullMeasurableSet
        subset := hsub
        lebesguePoint := fun x => (hpoints x x.property).2.1
        unit := fun x => (hpoints x x.property).2.2.1
        height := fun x => (hlimits x).1.comp (tendsto_add_atTop_nat M)
        depth := fun x => (hlimits x).2.comp (tendsto_add_atTop_nat M)
        radius := ?_ }
    intro x
    simpa only [htop] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (∞ : ℝ≥0∞)) atTop (𝓝 ∞))
  · refine
      { one_lt := hN
        countable_labels := fun n => (hC _ (hscale n)).2.1
        measurable_fiber := ?_
        measurable_A := fun _ => hF.nullMeasurableSet
        subset := fun _ => Subset.rfl
        radius := ?_
        eventually_mem := (ae_restrict_mem hF).mono fun _ hx => Eventually.of_forall fun _ => hx
        multiplicity := ?_ }
    · intro n l
      let label : F → ℕ × ℝ := fun x => ((P n x).k, (P n x).h)
      have hm : Measurable label := (hC _ (hscale n)).1
      have hi : MeasurableSet (Subtype.val '' (label ⁻¹' {l})) :=
        (MeasurableEmbedding.subtype_coe hF).measurableSet_image.mpr
          (hm (MeasurableSet.singleton l))
      have heq : {x : ℂ | ∃ hx : x ∈ F, label ⟨x, hx⟩ = l} =
          Subtype.val '' (label ⁻¹' {l}) := by
        ext x
        constructor
        · rintro ⟨hx, hl⟩
          exact ⟨⟨x, hx⟩, hl, rfl⟩
        · rintro ⟨⟨x, hx⟩, hl, rfl⟩
          exact ⟨hx, hl⟩
      rw [← heq] at hi
      exact hi.nullMeasurableSet
    · intro n x
      rw [htop]
      exact ENNReal.ofReal_lt_top
    · intro n y
      simp only [Nat.cast_one]
      apply Set.encard_le_one_iff.mpr
      rintro x z ⟨hx, hxy⟩ ⟨hz, hzy⟩
      exact congrArg Subtype.val (hinj n (hxy.trans hzy.symm))

/-- Accumulation at zero on a positive-area part of the line field forces
arbitrarily small positive-time returns of the omitted value. -/
theorem accumulation_implies_recurrence :
    Specs.YeChenExp.AccumulationRecurs.accumulation_implies_recurrence_type := by
  intro c μ E hμ hE hpos hpoints
  let δ := ⨅ j : {n : ℕ // 0 < n}, ‖a c j.val‖
  change δ = 0
  have hnonneg : 0 ≤ δ := le_ciInf fun _ => norm_nonneg _
  by_contra hδ
  have hδpos := lt_of_le_of_ne hnonneg (Ne.symm hδ)
  have hlower : BddBelow (range fun j : {n : ℕ // 0 < n} => ‖a c j.val‖) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact norm_nonneg _⟩
  have horbit (j : ℕ) (hj : 0 < j) : δ ≤ ‖a c j‖ := ciInf_le hlower ⟨j, hj⟩
  obtain ⟨F, R, ε, hc, hp, hs, hε, hf⟩ :=
    positive_compact_accumulation_set c μ E hμ hE hpos hpoints
  exact hp.ne' (nonreturn_source_area_zero c μ F R ε δ hμ hc.measurableSet hs hε hδpos horbit hf)

end YeChenExp
