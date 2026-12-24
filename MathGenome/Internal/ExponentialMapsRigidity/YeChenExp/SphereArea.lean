import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.SphereArea
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Area
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakData
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

noncomputable section

open MeasureTheory Filter Set D12Complex
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.SphereArea

private theorem density_measurable : Measurable sphericalAreaDensity := by
  unfold sphericalAreaDensity Specs.YeChenExp.Base.sphericalAreaDensity
  fun_prop

private theorem density_pos (z : ℂ) : 0 < sphericalAreaDensity z := by
  unfold sphericalAreaDensity Specs.YeChenExp.Base.sphericalAreaDensity
  exact ENNReal.ofReal_pos.mpr (by positivity)

private theorem plane_ac_density :
    planeArea ≪ planeArea.withDensity sphericalAreaDensity :=
  withDensity_absolutelyContinuous' density_measurable.aemeasurable
    (Eventually.of_forall fun z => (density_pos z).ne')

private theorem density_null (s : Set ℂ) :
    (∫⁻ z in s, sphericalAreaDensity z ∂planeArea) = 0 ↔ planeArea s = 0 := by
  rw [← withDensity_apply']
  exact ⟨fun h => plane_ac_density h, fun h => withDensity_absolutelyContinuous _ _ h⟩

theorem sphericalArea_finite_null : sphericalArea_finite_null_type := by
  intro s
  rw [sphericalArea_finite s, density_null]

private theorem ae_ne_zero : ∀ᵐ z : ℂ ∂planeArea, z ≠ 0 := by
  simp [ae_iff]

private theorem inversion_holomorphic :
    HolomorphicOn ({0}ᶜ : Set ℂ) (fun z => z⁻¹) :=
  ⟨isClosed_singleton.isOpen_compl, fun z hz =>
    (hasDerivAt_inv (show z ≠ 0 from hz)).differentiableAt⟩

theorem inversion_null : inversion_null_type := by
  intro s
  have forward (t : Set ℂ) (ht : planeArea t = 0) :
      planeArea ((fun z : ℂ => z⁻¹) ⁻¹' t) = 0 := by
    have h : (fun z : ℂ => z⁻¹) ⁻¹' t \ {0} = (fun z : ℂ => z⁻¹) '' (t \ {0}) := by
      ext z
      constructor
      · rintro ⟨hz, hz0⟩
        exact ⟨z⁻¹, ⟨hz, inv_ne_zero hz0⟩, inv_inv z⟩
      · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
        exact ⟨by simpa, inv_ne_zero hw0⟩
    have hz : planeArea ({0} : Set ℂ) = 0 := measure_singleton _
    rw [← measure_congr (sdiff_null_ae_eq_self (μ := planeArea) (s := (fun z : ℂ => z⁻¹) ⁻¹' t) hz), h]
    exact image_null _ _ inversion_holomorphic _ (sdiff_subset_compl _ _)
      (measure_mono_null sdiff_subset ht)
  exact ⟨fun h => by simpa [preimage_preimage, Function.comp_def] using forward _ h, forward s⟩

private theorem ae_inv {p : ℂ → Prop} (h : ∀ᵐ z ∂planeArea, p z) :
    ∀ᵐ z ∂planeArea, p z⁻¹ := by
  rw [ae_iff] at h ⊢
  exact (inversion_null {z | ¬ p z}).mpr h

private theorem derivative_density_inv {z : ℂ} (hz : z ≠ 0) :
    ENNReal.ofReal (‖deriv (fun z : ℂ => z⁻¹) z‖ ^ 2) * sphericalAreaDensity z⁻¹ =
      sphericalAreaDensity z := by
  rw [(hasDerivAt_inv hz).deriv]
  unfold sphericalAreaDensity Specs.YeChenExp.Base.sphericalAreaDensity
  rw [← ENNReal.ofReal_mul (by positivity)]
  simp only [norm_neg, norm_inv, norm_pow]
  have hn : (‖z‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hz
  congr 1
  field_simp
  ring

private theorem inversion_weighted_area (s : Set ℂ) :
    (∫⁻ z in (fun u : ℂ => u⁻¹) '' s, sphericalAreaDensity z ∂planeArea) =
      ∫⁻ z in s, sphericalAreaDensity z ∂planeArea := by
  let μ := planeArea.withDensity sphericalAreaDensity
  let invChart := MeasurableEquiv.inv ℂ
  have himage (t : Set ℂ) : invChart ⁻¹' t = (fun u : ℂ => u⁻¹) '' t := by
    ext z
    change z⁻¹ ∈ t ↔ z ∈ (fun u : ℂ => u⁻¹) '' t
    exact ⟨fun hz => ⟨z⁻¹, hz, inv_inv z⟩, by rintro ⟨u, hu, rfl⟩; simpa⟩
  have hmap : μ.map invChart = μ := by
    ext t ht
    rw [invChart.map_apply, himage]
    change (planeArea.withDensity sphericalAreaDensity) _ =
      (planeArea.withDensity sphericalAreaDensity) t
    simp only [withDensity_apply']
    have hcut :
        (fun u : ℂ => u⁻¹) '' t \ {0} = (fun u : ℂ => u⁻¹) '' (t \ {0}) := by
      ext z
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, h⟩
        exact ⟨u, ⟨hu, fun hu0 => h (by simp [Set.mem_singleton_iff.mp hu0])⟩, rfl⟩
      · rintro ⟨u, ⟨hu, h⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, inv_ne_zero h⟩
    have hremove (A : Set ℂ) : planeArea.restrict (A \ {0}) = planeArea.restrict A :=
      Measure.restrict_congr_set (sdiff_null_ae_eq_self (measure_singleton _))
    have ht' : NullMeasurableSet (t \ {0}) planeArea := (ht.diff (measurableSet_singleton (0 : ℂ))).nullMeasurableSet
    calc
      _ = ∫⁻ z in (fun u : ℂ => u⁻¹) '' (t \ {0}), sphericalAreaDensity z ∂planeArea := by
        rw [← hcut, hremove]
      _ = ∫⁻ z in t \ {0}, sphericalAreaDensity z ∂planeArea := by
        rw [conformal_change _ _ _ inversion_holomorphic (sdiff_subset_compl _ _) ht'
          (fun _ _ _ _ h => inv_injective h)]
        exact setLIntegral_congr_fun₀ ht' (fun _ hz => derivative_density_inv hz.2)
      _ = _ := by rw [hremove]
  have h := congrArg (fun m : Measure ℂ => m s) hmap
  change (μ.map invChart) s = μ s at h
  rw [invChart.map_apply, himage] at h
  simpa only [μ, withDensity_apply'] using h

theorem sphericalArea_reciprocal : sphericalArea_reciprocal_type := by
  intro s
  have hzero : sphericalArea ({sphereInfty} : Set Sphere) = 0 := sphericalArea_infty
  have hcut : infinityParametrization '' s \ {sphereInfty} =
      sphereFinite '' ((fun z : ℂ => z⁻¹) '' (s \ {0})) := by
    ext p
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hp⟩
      have hz0 : z ≠ 0 := fun he => hp (by simp [he, infinityParametrization])
      exact ⟨z⁻¹, ⟨z, ⟨hz, hz0⟩, rfl⟩, by simp [infinityParametrization, hz0]⟩
    · rintro ⟨w, ⟨z, ⟨hz, hz0⟩, rfl⟩, rfl⟩
      exact ⟨⟨z, hz, by simp [infinityParametrization, show z ≠ 0 from hz0]⟩,
        OnePoint.coe_ne_infty _⟩
  -- First work off the singleton at infinity, then restore the null singleton.
  rw [← measure_congr (sdiff_null_ae_eq_self (s := infinityParametrization '' s) hzero),
    hcut, sphericalArea_finite]
  rw [inversion_weighted_area,
    Measure.restrict_congr_set (sdiff_null_ae_eq_self (measure_singleton _))]

theorem sphericalArea_reciprocal_null : sphericalArea_reciprocal_null_type := by
  intro s
  rw [sphericalArea_reciprocal s, density_null]

theorem sphericalArea_chart_points : sphericalArea_chart_points_type := by
  refine ⟨sphericalArea_infty, ?_⟩
  simpa using (sphericalArea_finite_null ({0} : Set ℂ)).mpr (measure_singleton _)

private def reciprocalPhase (u : ℂ) : ℂ :=
  starRingEnd ℂ (reciprocalDerivative u) / reciprocalDerivative u

private theorem reciprocalPhase_measurable : Measurable reciprocalPhase := by
  unfold reciprocalPhase reciprocalDerivative Specs.YeChenExp.WeakData.reciprocalDerivative
  fun_prop

private theorem reciprocalPhase_norm {u : ℂ} (hu : u ≠ 0) : ‖reciprocalPhase u‖ = 1 := by
  have hd : reciprocalDerivative u ≠ 0 := by
    simp [reciprocalDerivative, Specs.YeChenExp.WeakData.reciprocalDerivative, hu]
  simp [reciprocalPhase, norm_ne_zero_iff.mpr hd]

private theorem chart_formula (β : ℂ → ℂ) {u : ℂ} (hu : u ≠ 0) :
    beltramiInChart .reciprocal β u = β u⁻¹ * reciprocalPhase u :=
  reciprocal_beltrami β u hu

private theorem ae_chart_formula (β : ℂ → ℂ) :
    beltramiInChart .reciprocal β =ᵐ[planeArea] fun u => β u⁻¹ * reciprocalPhase u :=
  ae_ne_zero.mono fun _ hu => chart_formula β hu

theorem beltrami_chart_classes : beltrami_chart_classes_type := by
  intro β γ
  change γ =ᵐ[planeArea] (fun u => β u⁻¹ * reciprocalPhase u) ↔ _
  exact ⟨fun h => h.trans (ae_chart_formula β).symm, fun h => h.trans (ae_chart_formula β)⟩

private theorem inv_quasiMeasurePreserving :
    QuasiMeasurePreserving (fun z : ℂ => z⁻¹) planeArea planeArea :=
  ⟨measurable_inv, Measure.AbsolutelyContinuous.mk fun s hs h =>
    (Measure.map_apply measurable_inv hs).trans ((inversion_null s).mpr h)⟩

private theorem chart_norm {β : ℂ → ℂ} {u : ℂ} (hu : u ≠ 0) :
    ‖beltramiInChart .reciprocal β u‖ = ‖β u⁻¹‖ := by
  rw [chart_formula β hu, norm_mul, reciprocalPhase_norm hu, mul_one]

theorem beltrami_chart_measurable : beltrami_chart_measurable_type := by
  intro c β
  cases c with
  | finite => rfl
  | reciprocal =>
    constructor
    · intro h
      have h' := h.comp_quasiMeasurePreserving inv_quasiMeasurePreserving
      refine (h'.div ((reciprocalPhase_measurable.comp measurable_inv).aemeasurable)).congr ?_
      filter_upwards [ae_ne_zero] with u hu
      have hn : reciprocalPhase u⁻¹ ≠ 0 := by
        exact norm_ne_zero_iff.mp (by rw [reciprocalPhase_norm (inv_ne_zero hu)]; norm_num)
      change beltramiInChart .reciprocal β u⁻¹ / reciprocalPhase u⁻¹ = β u
      rw [chart_formula β (inv_ne_zero hu), inv_inv, mul_div_cancel_right₀ _ hn]
    · intro h
      exact ((h.comp_quasiMeasurePreserving inv_quasiMeasurePreserving).mul
        reciprocalPhase_measurable.aemeasurable).congr (ae_chart_formula β).symm

theorem beltrami_chart_bound : beltrami_chart_bound_type := by
  intro c β k
  cases c with
  | finite => rfl
  | reciprocal =>
    constructor
    · intro h
      filter_upwards [ae_inv h, ae_ne_zero] with u hb hu
      rwa [chart_norm (inv_ne_zero hu), inv_inv] at hb
    · intro h
      filter_upwards [ae_inv h, ae_ne_zero] with u hb hu
      rwa [chart_norm hu]

theorem beltrami_chart_congr : beltrami_chart_congr_type := by
  intro c β γ
  cases c with
  | finite => rfl
  | reciprocal =>
    constructor
    · intro h
      filter_upwards [ae_inv h, ae_ne_zero] with u he hu
      have hi := inv_ne_zero hu
      have hn : reciprocalPhase u⁻¹ ≠ 0 := norm_ne_zero_iff.mp (by simp [reciprocalPhase_norm hi])
      change beltramiInChart .reciprocal β u⁻¹ = beltramiInChart .reciprocal γ u⁻¹ at he
      rw [chart_formula β hi, chart_formula γ hi, inv_inv] at he
      exact mul_right_cancel₀ hn he
    · intro h
      filter_upwards [ae_inv h, ae_ne_zero] with u he hu
      change beltramiInChart .reciprocal β u = beltramiInChart .reciprocal γ u
      rw [chart_formula β hu, chart_formula γ hu, he]

theorem beltrami_chart_dist : beltrami_chart_dist_type := by
  intro β γ u hu
  change dist (beltramiInChart .reciprocal β u) (beltramiInChart .reciprocal γ u) = _
  rw [chart_formula β hu, chart_formula γ hu, dist_eq_norm_sub, ← sub_mul,
    norm_mul, reciprocalPhase_norm hu, mul_one, dist_eq_norm_sub]

theorem beltrami_chart_locallyL2 : beltrami_chart_locallyL2_type := by
  intro c β k hβ hb K hK _
  let : IsFiniteMeasure (planeArea.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact MemLp.of_bound ((beltrami_chart_measurable c β).mpr hβ).restrict.aestronglyMeasurable k
    (ae_restrict_of_ae ((beltrami_chart_bound c β k).mpr hb))

theorem conformal_pullback_null : conformal_pullback_null_type := by
  intro U f hf hd s hs
  refine preimage_null U f hf (fun z hz => ?_) s hs
  by_contra! h
  have hconst : f =ᶠ[𝓝 z] fun _ => f z := by
    filter_upwards [connectedComponentIn_mem_nhds (hf.1.mem_nhds hz)] with w hw
    exact h w hw
  exact hd z hz (by rw [hconst.deriv_eq, deriv_const])

theorem beltrami_pullback_comp : beltrami_pullback_comp_type := by
  intro f g β z a b hf hg ha hb
  unfold Specs.YeChenExp.Field.pullback
  rw [(hg.comp z hf).deriv, hf.deriv, hg.deriv, map_mul]
  simp only [Function.comp_apply]
  rw [mul_div_mul_comm]
  ring

private theorem finite_inclusion_quasiMeasurePreserving :
    QuasiMeasurePreserving sphereFinite planeArea sphericalArea := by
  let e : MeasurableEmbedding sphereFinite := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  refine ⟨e.measurable, ?_⟩
  -- The quasi-measure-preserving direction needed for almost-everywhere
  -- convergence follows directly from the strictly positive chart density.
  intro s hs
  change (Measure.map sphereFinite (planeArea.withDensity sphericalAreaDensity)) s = 0 at hs
  rw [e.map_apply] at hs
  rw [e.map_apply]
  exact plane_ac_density hs

private theorem tendsto_eLpNorm_two_of_ae_zero {μ : Measure ℂ} [IsFiniteMeasure μ]
    {F : ℕ → ℂ → ℂ} {C : ℝ}
    (hm : ∀ n, AEMeasurable (F n) μ) (hb : ∀ n, ∀ᵐ z ∂μ, ‖F n z‖ ≤ C)
    (ht : ∀ᵐ z ∂μ, Tendsto (fun n => F n z) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (F n) 2 μ) atTop (𝓝 0) := by
  have h :
      Tendsto (fun n => ∫⁻ z, ‖F n z‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := μ)]
    refine tendsto_lintegral_of_dominated_convergence'
      (fun _ => ENNReal.ofReal C ^ (2 : ℝ)) (fun n => (hm n).enorm.pow_const _) ?_ ?_ ?_
    · intro n
      filter_upwards [hb n] with z hz
      exact ENNReal.rpow_le_rpow (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hz)
        (by norm_num)
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp))
        (measure_lt_top μ _).ne
    · filter_upwards [ht] with z hz
      simpa [Function.comp_def] using (ENNReal.continuous_rpow_const (y := 2)).continuousAt.tendsto.comp hz.enorm
  have hnorm n := eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞))
    (by norm_num) (by norm_num) (hm n).aestronglyMeasurable
  simp_rw [hnorm, ENNReal.toReal_ofNat]
  simpa [Function.comp_def] using (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt.tendsto.comp h

theorem beltrami_tendsto_localL2 : beltrami_tendsto_localL2_type := by
  intro ι l _ β γ k hβ hγ hbβ hbγ hconv c K hK
  let μ := planeArea.restrict K
  let : IsFiniteMeasure μ := ⟨by
    change planeArea.restrict K univ < ∞
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hs : TendstoInMeasure sphericalArea (fun n p => β (ns n) (finiteCoordinate p))
      atTop (fun p => γ (finiteCoordinate p)) := fun ε hε => (hconv ε hε).comp hns
  obtain ⟨ms, _, hms⟩ := hs.exists_seq_tendsto_ae
  have hfinite : ∀ᵐ z ∂planeArea, Tendsto (fun n => β (ns (ms n)) z) atTop (𝓝 (γ z)) := by
    simpa only [finiteCoordinate_sphereFinite] using finite_inclusion_quasiMeasurePreserving.ae hms
  have hchart : ∀ᵐ z ∂planeArea, Tendsto
      (fun n => beltramiInChart c (β (ns (ms n))) z) atTop (𝓝 (beltramiInChart c γ z)) := by
    cases c with
    | finite => exact hfinite
    | reciprocal =>
      filter_upwards [ae_inv hfinite, ae_ne_zero] with z hz hz0
      simpa only [chart_formula _ hz0] using hz.mul_const (reciprocalPhase z)
  refine ⟨ms, tendsto_eLpNorm_two_of_ae_zero (C := k + k) ?_ ?_ ?_⟩
  · intro n
    exact (((beltrami_chart_measurable c _).mpr (hβ _)).sub
      ((beltrami_chart_measurable c _).mpr hγ)).restrict
  · intro n
    apply ae_restrict_of_ae
    filter_upwards [(beltrami_chart_bound c _ k).mpr (hbβ (ns (ms n))),
      (beltrami_chart_bound c γ k).mpr hbγ] with z hf hg
    exact (norm_sub_le _ _).trans (add_le_add hf hg)
  · apply ae_restrict_of_ae
    filter_upwards [hchart] with z hz
    simpa using hz.sub_const (beltramiInChart c γ z)

end YeChenExp
