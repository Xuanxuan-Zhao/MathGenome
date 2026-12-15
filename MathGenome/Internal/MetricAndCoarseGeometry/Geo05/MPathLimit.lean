import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MPathImages
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MWTopology
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MPathLimit

/-! Compactness and optimality of limits of embedded dynamical plans. -/

open Filter MeasureTheory unitInterval
open scoped Topology

namespace Geo05.MPathLimit

open MPathImages

universe u v w

section Ambient

variable {Z : Type w} [MetricSpace Z]

section Compact

variable [CompactSpace Z]

private theorem plan_subsequence (plans : ℕ → DynamicalPlan Z) :
    ∃ (plan : DynamicalPlan Z) (sub : ℕ → ℕ),
      StrictMono sub ∧ Tendsto (plans ∘ sub) atTop (𝓝 plan) := by
  let : CompactSpace (GeodesicPath Z) := MPathCompact.compactSpace
  exact CompactSpace.tendsto_subseq plans

private theorem measure_compl_zero_of_tendsto
    (ρj : ℕ → DynamicalPlan Z) (ρ : DynamicalPlan Z)
    (hρ : Tendsto ρj atTop (𝓝 ρ)) (f : C(GeodesicPath Z, ℝ))
    (hf : ∀ γ, 0 ≤ f γ) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hbound : ∀ j, ∀ᵐ γ ∂(ρj j).toMeasure, f γ ≤ r j) :
    ρ.toMeasure {γ | f γ = 0}ᶜ = 0 := by
  let : CompactSpace (GeodesicPath Z) := MPathCompact.compactSpace
  have hIntegral : Tendsto (fun j => ∫ γ, f γ ∂(ρj j).toMeasure) atTop
      (𝓝 (∫ γ, f γ ∂ρ.toMeasure)) :=
    (ProbabilityMeasure.continuous_integral_continuousMap f).continuousAt.tendsto.comp hρ
  have hZero : Tendsto (fun j => ∫ γ, f γ ∂(ρj j).toMeasure) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun j => integral_nonneg hf) (fun j => by
        simpa using integral_mono_of_nonneg (ae_of_all _ hf)
          (integrable_const (r j)) (hbound j))
  have hInt : Integrable f ρ.toMeasure :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAE := (integral_eq_zero_iff_of_nonneg hf hInt).mp (tendsto_nhds_unique hIntegral hZero)
  exact ae_iff.mp hAE

end Compact

variable [MeasurableSpace Z] [BorelSpace Z]

private theorem continuous_timeMarginal (t : I) :
    Continuous (timeMarginal (X := Z) t) :=
  ProbabilityMeasure.continuous_map (GeodesicPath.continuous_eval t)

private theorem continuous_endpointLaw [CompactSpace Z] :
    Continuous (endpointLaw (X := Z)) :=
  ProbabilityMeasure.continuous_map GeodesicPath.continuous_endpoints

private theorem optimal_of_tendsto [CompactSpace Z]
    {ν₀j ν₁j : ℕ → ProbabilityMeasure Z} {ν₀ ν₁ : ProbabilityMeasure Z}
    {qj : ℕ → ProbabilityMeasure (Z × Z)} {q : ProbabilityMeasure (Z × Z)}
    (h₀ : Tendsto ν₀j atTop (𝓝 ν₀)) (h₁ : Tendsto ν₁j atTop (𝓝 ν₁))
    (hq : Tendsto qj atTop (𝓝 q)) (hopt : ∀ j, IsOptimalCoupling (ν₀j j) (ν₁j j) (qj j)) :
    IsOptimalCoupling ν₀ ν₁ q := by
  have hmap₀ : Tendsto (fun j => (qj j).map Prod.fst) atTop (𝓝 (q.map Prod.fst)) :=
    (ProbabilityMeasure.continuous_map continuous_fst).continuousAt.tendsto.comp hq
  have hmap₁ : Tendsto (fun j => (qj j).map Prod.snd) atTop (𝓝 (q.map Prod.snd)) :=
    (ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp hq
  have hqMem : q ∈ couplings ν₀ ν₁ := by
    constructor
    · exact tendsto_nhds_unique hmap₀ (h₀.congr fun j => (hopt j).1.1.symm)
    · exact tendsto_nhds_unique hmap₁ (h₁.congr fun j => (hopt j).1.2.symm)
  let e := (WassersteinSpace.homeomorphProbabilityMeasure (X := Z)).symm
  have hW : Tendsto (fun j => W2 (ν₀j j) (ν₁j j)) atTop (𝓝 (W2 ν₀ ν₁)) := by
    have he₀ : Tendsto (fun j => e (ν₀j j)) atTop (𝓝 (e ν₀)) :=
      e.continuous.continuousAt.tendsto.comp h₀
    have he₁ : Tendsto (fun j => e (ν₁j j)) atTop (𝓝 (e ν₁)) :=
      e.continuous.continuousAt.tendsto.comp h₁
    have he (ν : ProbabilityMeasure Z) : WassersteinSpace.equivProbabilityMeasure Z (e ν) = ν :=
      (WassersteinSpace.homeomorphProbabilityMeasure (X := Z)).apply_symm_apply ν
    simpa only [WassersteinSpace.dist_eq_w2, he] using he₀.dist he₁
  apply (isOptimalCoupling_iff_cost_eq_w2_sq ν₀ ν₁ q hqMem).mpr
  exact tendsto_nhds_unique (continuous_transportCost.continuousAt.tendsto.comp hq)
    ((hW.pow 2).congr fun j =>
      ((isOptimalCoupling_iff_cost_eq_w2_sq _ _ _ (hopt j).1).mp (hopt j)).symm)

end Ambient

/-- Extract one ambient path-law limit and pull it back to an optimal plan on the limit space. -/
theorem embeddedSubsequence : Specs.MPathLimit.embeddedSubsequence.{u,v,w} := by
  intro Xj X Z _ _ _ _ _ _ _ _ _ _ _ _ ij i hj hi hHaus μ₀j μ₁j μ₀ μ₁ plans
    hopt h₀ h₁
  let ρj : ℕ → DynamicalPlan Z := fun j => (plans j).map (mapPath (hj j))
  obtain ⟨ρ, sub, hsub, hρ⟩ := plan_subsequence ρj
  let : Nonempty X := μ₀.nonempty
  let r : ℕ → ℝ := fun j => Metric.hausdorffDist (Set.range (ij j)) (Set.range i)
  have hbound (j : ℕ) (γ : GeodesicPath (Xj j)) :
      imageDistance i (mapPath (hj j) γ) ≤ r j := by
    let : Nonempty (Xj j) := (μ₀j j).nonempty
    have hfinite : Metric.hausdorffEDist (Set.range (ij j)) (Set.range i) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (Set.range_nonempty _) (Set.range_nonempty _)
        ((isCompact_range (hj j).continuous).isBounded)
        ((isCompact_range hi.continuous).isBounded)
    apply (imageDistance_le_iff i _ _).mpr
    intro t
    rw [eval_mapPath]
    exact Metric.infDist_le_hausdorffDist_of_mem (Set.mem_range_self _) hfinite
  have hnull : ρ.toMeasure {γ | imageDistance i γ = 0}ᶜ = 0 := by
    refine measure_compl_zero_of_tendsto (ρj ∘ sub) ρ hρ
      ⟨imageDistance i, continuous_imageDistance i⟩ (fun γ => ?_)
      (r ∘ sub) (hHaus.comp hsub.tendsto_atTop) (fun k => ?_)
    · exact Metric.infDist_nonneg.trans
        ((imageDistance_le_iff i γ _).mp le_rfl 0)
    · change ∀ᵐ γ ∂((plans (sub k)).map (mapPath (hj (sub k)))).toMeasure,
        imageDistance i γ ≤ r (sub k)
      rw [ProbabilityMeasure.toMeasure_map]
      have hm : MeasurableSet {γ | imageDistance i γ ≤ r (sub k)} :=
        (continuous_imageDistance i).measurable (measurableSet_Iic : MeasurableSet (Set.Iic (r (sub k))))
      exact (ae_map_iff (mapPath_isometry (hj (sub k))).continuous.measurable.aemeasurable
        hm).mpr (ae_of_all _ (hbound (sub k)))
  obtain ⟨plan, hplan, _⟩ := (plan_pullback_iff hi ρ).mp hnull
  have hq : Tendsto (fun k => endpointLaw (ρj (sub k))) atTop (𝓝 (endpointLaw ρ)) :=
    continuous_endpointLaw.continuousAt.tendsto.comp hρ
  have hoptρ : IsOptimalDynamicalPlan (μ₀.map i) (μ₁.map i) ρ :=
    optimal_of_tendsto (h₀.comp hsub.tendsto_atTop) (h₁.comp hsub.tendsto_atTop) hq
      (fun k => (isOptimalDynamicalPlan_map_iff (hj (sub k)) _ _ _).mpr (hopt (sub k)))
  have hoptPlan : IsOptimalDynamicalPlan μ₀ μ₁ plan := by
    apply (isOptimalDynamicalPlan_map_iff hi _ _ _).mp
    rwa [hplan]
  refine ⟨sub, plan, hsub, hoptPlan, ?_, ?_, ?_⟩
  · exact hplan.symm ▸ hρ
  · intro t
    have ht : Tendsto (fun k => timeMarginal t (ρj (sub k))) atTop
        (𝓝 (timeMarginal t ρ)) :=
      (continuous_timeMarginal t).continuousAt.tendsto.comp hρ
    rw [← hplan] at ht
    simp only [ρj, timeMarginal_map] at ht
    exact ht
  · rw [← hplan] at hq
    simp only [ρj, endpointLaw_map] at hq
    exact hq

/-- Extract one subsequence directly in the fixed intrinsic path space. -/
theorem intrinsicSubsequence : Specs.MPathLimit.intrinsicSubsequence.{u} := by
  intro X _ _ _ _ μ₀j μ₁j μ₀ μ₁ plans hopt h₀ h₁
  obtain ⟨plan, sub, hsub, hplan⟩ := plan_subsequence plans
  have hq : Tendsto (fun k => endpointLaw (plans (sub k))) atTop (𝓝 (endpointLaw plan)) :=
    continuous_endpointLaw.continuousAt.tendsto.comp hplan
  refine ⟨sub, plan, hsub, ?_, hplan, fun t => ?_, hq⟩
  · exact optimal_of_tendsto (h₀.comp hsub.tendsto_atTop) (h₁.comp hsub.tendsto_atTop) hq
      (fun k => hopt (sub k))
  · exact (continuous_timeMarginal t).continuousAt.tendsto.comp hplan

end Geo05.MPathLimit
