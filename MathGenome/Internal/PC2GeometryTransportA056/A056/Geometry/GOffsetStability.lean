import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GOffsetBody
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GOffsetStability
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Indicator

open Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace
universe u
namespace A056.Geometry

private theorem other_row_ae_ne {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {ι : Type} [Finite ι] (u : ι → V) (a : ι → ℝ)
    (hinj : Function.Injective u) (hu : ∀ i, ‖u i‖ = 1)
    (hi : (interior (rowPolyhedron u a)).Nonempty) {i j : ι} (hne : j ≠ i) :
    ∀ᵐ y : (ℝ ∙ u i)ᗮ ∂volume, ⟪u j, (y : V) + a i • u i⟫ ≠ a j := by
  let H : AffineSubspace ℝ (ℝ ∙ u i)ᗮ :=
    { carrier := {y | ⟪u j, (y : V) + a i • u i⟫ = a j}
      smul_vsub_vadd_mem' := by
        intro c x y z hx hy hz
        simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Submodule.coe_add,
          Submodule.coe_smul_of_tower, Submodule.coe_sub, inner_add_right,
          real_inner_smul_right, inner_sub_right] at *
        rw [show ⟪u j, (x : V)⟫ - ⟪u j, (y : V)⟫ = 0 by linarith, mul_zero, zero_add]
        exact hz }
  have proper : H ≠ ⊤ := by
    intro he
    have hall (y : (ℝ ∙ u i)ᗮ) : ⟪u j, (y : V) + a i • u i⟫ = a j := by
      change y ∈ H
      rw [he]
      trivial
    have hz := hall 0
    simp only [Submodule.coe_zero, zero_add] at hz
    have hm : u j ∈ ℝ ∙ u i := by
      rw [← Submodule.orthogonal_orthogonal (ℝ ∙ u i)]
      intro y hy
      rw [real_inner_comm]
      have h := hall ⟨y,hy⟩
      rw [inner_add_right, hz] at h
      exact add_right_cancel (h.trans (zero_add _).symm)
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
    have habs := congrArg norm hc
    rw [norm_smul, hu, hu, mul_one, Real.norm_eq_abs] at habs
    rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
    · rw [one_smul] at hc
      exact hne (hinj hc.symm)
    rw [neg_one_smul] at hc
    obtain ⟨p,hp⟩ := hi
    obtain ⟨r,hr,hrp⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    have hj := interior_subset hp j
    have hball : p + (r/2) • u i ∈ ball p r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hu, mul_one]
      linarith
    have hq := hrp hball i
    rw [← hc, inner_neg_left] at hj hz
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at hz
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at hq
    linarith
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact Measure.addHaar_affineSubspace volume H proper

theorem continuousAt_offsetArea :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {ι : Type} [Finite ι] (u : ι → V) (a : ι → ℝ),
    2 ≤ Module.finrank ℝ V → Function.Injective u → (∀ i, ‖u i‖ = 1) →
    Bornology.IsBounded (rowPolyhedron u a) → (interior (rowPolyhedron u a)).Nonempty →
    ∀ i, ContinuousAt (fun b => volume.real
      {y : (ℝ ∙ u i)ᗮ | (y : V) + b i • u i ∈ rowPolyhedron u b}) a := by
  classical
  intro V _ _ _ _ _ ι _ u a hd hinj hu hb hi i
  let S (b : ι → ℝ) := {y : (ℝ ∙ u i)ᗮ | (y : V) + b i • u i ∈ rowPolyhedron u b}
  have meas (b : ι → ℝ) : MeasurableSet (S b) := by
    change MeasurableSet {y : (ℝ ∙ u i)ᗮ | ∀ j, ⟪u j, (y : V) + b i • u i⟫ ≤ b j}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      (isClosed_le (continuous_const.inner (continuous_subtype_val.add continuous_const))
        continuous_const).measurableSet
  obtain ⟨R,hR⟩ := (offsetBody u a hd hinj hu hb hi).2.1
  let D := closedBall (0 : (ℝ ∙ u i)ᗮ) (R + (‖a i‖ + 1))
  have sub : ∀ᶠ b in 𝓝 a, S b ⊆ D := by
    have hn : ∀ᶠ b in 𝓝 a, ‖b i‖ < ‖a i‖ + 1 :=
      (continuous_apply i).norm.continuousAt.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hR, hn] with b h hbi
    intro y hy
    have hm := h.1 hy
    rw [mem_closedBall, dist_zero_right] at hm
    have q := norm_sub_le ((y : V) + b i • u i) (b i • u i)
    rw [add_sub_cancel_right, norm_smul, hu, mul_one] at q
    exact mem_closedBall_zero_iff.mpr (q.trans (add_le_add hm hbi.le))
  let F (b : ι → ℝ) := (S b).indicator (1 : (ℝ ∙ u i)ᗮ → ℝ)
  have ev : ∀ᵐ y : (ℝ ∙ u i)ᗮ ∂volume, ∀ᶠ b in 𝓝 a, F b y = F a y := by
    have hrows : ∀ᵐ y : (ℝ ∙ u i)ᗮ ∂volume, ∀ j, ∀ᶠ b in 𝓝 a,
        ⟪u j, (y : V) + b i • u i⟫ ≤ b j ↔ ⟪u j, (y : V) + a i • u i⟫ ≤ a j := by
      apply ae_all_iff.mpr
      intro j
      by_cases he : j = i
      · subst j
        apply Eventually.of_forall
        intro y
        apply Eventually.of_forall
        intro b
        simp [inner_add_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property,
          real_inner_smul_right, hu]
      filter_upwards [other_row_ae_ne u a hinj hu hi he] with y hy
      have hc : Continuous (fun b : ι → ℝ => ⟪u j, (y : V) + b i • u i⟫) :=
        continuous_const.inner (continuous_const.add ((continuous_apply i).smul continuous_const))
      rcases hy.lt_or_gt with h | h
      · filter_upwards [isOpen_lt hc (continuous_apply j) |>.mem_nhds h] with b h'
        exact iff_of_true (le_of_lt h') h.le
      · filter_upwards [isOpen_lt (continuous_apply j) hc |>.mem_nhds h] with b h'
        exact iff_of_false (not_le_of_gt h') h.not_ge
    filter_upwards [hrows] with y hy
    filter_upwards [eventually_all.mpr hy] with b h
    have iff : y ∈ S b ↔ y ∈ S a := forall_congr' h
    simp only [F, Set.indicator, iff]
  have lim : Tendsto (fun b => ∫ y, F b y ∂volume) (𝓝 a) (𝓝 (∫ y, F a y ∂volume)) := by
    apply tendsto_integral_filter_of_dominated_convergence (D.indicator 1)
    · exact Eventually.of_forall fun b => aestronglyMeasurable_const.indicator (meas b)
    · filter_upwards [sub] with b h
      apply Eventually.of_forall
      intro y
      by_cases hy : y ∈ S b
      · simp [F, hy, h hy]
      · by_cases hd' : y ∈ D <;> simp [F, hy, hd']
    · apply (integrable_indicator_iff measurableSet_closedBall).mpr
      exact integrableOn_const measure_closedBall_lt_top.ne
    · filter_upwards [ev] with y hy
      exact tendsto_const_nhds.congr' (hy.mono fun _ h => h.symm)
  simpa only [F, integral_indicator_one (meas _), ContinuousAt, S] using lim

end A056.Geometry
