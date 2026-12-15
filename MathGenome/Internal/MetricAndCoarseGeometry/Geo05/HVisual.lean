import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HChainMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HConvergence
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HProductTripod
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HSlimTripod
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HVisual

/-! The chain construction of visual metrics for the ray boundary. -/

namespace Geo05

open Filter TopologicalSpace
open scoped ENNReal NNReal Topology

universe u

variable {X : Type u} [MetricSpace X] {o : X}

open HVisualSpec (rayProduct IsVisualMetric)

noncomputable def visualCost (r : RayBoundary o → GeodesicRay o)
    (a : ℝ) (ξ η : RayBoundary o) : ℝ :=
  HVisualSpec.visualCost r a ξ η

private theorem visualCost_self (r : RayBoundary o → GeodesicRay o) (a : ℝ) (ξ : RayBoundary o) :
    visualCost r a ξ ξ = 0 := by
  exact ite_eq_left rfl

private theorem visualCost_of_ne (r : RayBoundary o → GeodesicRay o) (a : ℝ)
    {ξ η : RayBoundary o} (h : ξ ≠ η) :
    visualCost r a ξ η = Real.exp (-a * (rayProduct r ξ η).toReal) := by
  exact ite_eq_right (show ¬ (ξ : RayClassSpec.RayBoundary o) = η from h)

private theorem rayProduct_eq_top_iff (hG : Geodesic X) {τ : ℝ}
    (hτ : UniformTripodFiberBound X τ) (r : RayBoundary o → GeodesicRay o)
    (hr : ∀ ξ, RayBoundary.ofRay (r ξ) = ξ) (ξ η : RayBoundary o) :
    rayProduct r ξ η = ⊤ ↔ ξ = η := by
  change extendedGromovProduct o (.inr (r ξ)) (.inr (r η)) = ⊤ ↔ ξ = η
  rw [rayProduct_eq_top_iff_rayAsymptotic hG hτ, ← RayBoundary.ofRay_eq_iff, hr, hr]

private theorem visualCost_nonneg (r : RayBoundary o → GeodesicRay o) (a : ℝ)
    (ξ η : RayBoundary o) : 0 ≤ visualCost r a ξ η := by
  rcases eq_or_ne ξ η with rfl | h
  · rw [visualCost_self]
  · rw [visualCost_of_ne r a h]
    exact (Real.exp_pos _).le

private theorem visualCost_max (r : RayBoundary o → GeodesicRay o)
    (hfinite : ∀ {ξ η}, ξ ≠ η → rayProduct r ξ η ≠ ⊤)
    {κ a : ℝ} (hκ : ProductInequality o κ) (ha : 0 < a) (ξ η ζ : RayBoundary o) :
    visualCost r a ξ ζ ≤ Real.exp (a * κ) * max (visualCost r a ξ η) (visualCost r a η ζ) := by
  have hK : 1 ≤ Real.exp (a * κ) := Real.one_le_exp (mul_nonneg ha.le hκ.1)
  have h₁ (x y : RayBoundary o) :
      visualCost r a x y ≤ Real.exp (a * κ) * visualCost r a x y := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (visualCost_nonneg r a x y)
  by_cases hxz : ξ = ζ
  · subst ζ
    rw [visualCost_self]
    exact mul_nonneg (Real.exp_pos _).le
      ((visualCost_nonneg r a ξ η).trans (le_max_left _ _))
  by_cases hxy : ξ = η
  · subst η
    exact (h₁ ξ ζ).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le)
  by_cases hyz : η = ζ
  · subst ζ
    exact (h₁ ξ η).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le)
  have hadd : rayProduct r ξ ζ + ENNReal.ofReal κ ≠ ⊤ := by
    simp [hfinite hxz]
  have hle := ENNReal.toReal_mono hadd
    (extendedGromovProduct_inequality hκ (.inr (r ξ)) (.inr (r η)) (.inr (r ζ)))
  change (min (rayProduct r ξ η) (rayProduct r η ζ)).toReal ≤
    (rayProduct r ξ ζ + ENNReal.ofReal κ).toReal at hle
  rw [ENNReal.toReal_min (hfinite hxy) (hfinite hyz),
    ENNReal.toReal_add (hfinite hxz) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hκ.1] at hle
  rw [visualCost_of_ne r a hxz, visualCost_of_ne r a hxy, visualCost_of_ne r a hyz]
  have hexp (p : ℝ) (hp : p ≤ (rayProduct r ξ ζ).toReal + κ) :
      Real.exp (-a * (rayProduct r ξ ζ).toReal) ≤ Real.exp (a * κ) * Real.exp (-a * p) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hp ha.le]
  rcases le_total (rayProduct r ξ η).toReal (rayProduct r η ζ).toReal with h | h
  · rw [min_eq_left h] at hle
    exact (hexp _ hle).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le)
  · rw [min_eq_right h] at hle
    exact (hexp _ hle).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le)

/-- The metric made from the charges has exactly the product divergence criterion. -/
private theorem metric_tendsto_iff_product (r : RayBoundary o → GeodesicRay o)
    (htop : ∀ ξ η, rayProduct r ξ η = ⊤ ↔ ξ = η)
    {a : ℝ} (ha : 0 < a) (m : MetricSpace (RayBoundary o))
    (hbound : ∀ ξ η, visualCost r a ξ η / 2 ≤ m.toDist.dist ξ η ∧
      m.toDist.dist ξ η ≤ visualCost r a ξ η)
    (u : ℕ → RayBoundary o) (ξ : RayBoundary o) :
    Tendsto u atTop (@nhds _ m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace ξ) ↔
      Tendsto (fun n => rayProduct r (u n) ξ) atTop (𝓝 ⊤) := by
  let := m
  have hfinite {η : RayBoundary o} (h : η ≠ ξ) : rayProduct r η ξ ≠ ⊤ :=
    fun ht => h ((htop η ξ).mp ht)
  rw [Metric.tendsto_nhds, ENNReal.tendsto_nhds_top_iff_nnreal]
  constructor
  · intro hm R
    filter_upwards [hm (Real.exp (-a * (R : ℝ)) / 2) (by positivity)] with n hn
    rcases eq_or_ne (u n) ξ with heq | hne
    · rw [(htop _ _).mpr heq]
      exact ENNReal.coe_lt_top
    · have hb := (hbound (u n) ξ).1
      rw [visualCost_of_ne r a hne] at hb
      have hexp : Real.exp (-a * (rayProduct r (u n) ξ).toReal) <
          Real.exp (-a * (R : ℝ)) := by linarith
      have hlt := (Real.exp_lt_exp.mp hexp)
      rw [ENNReal.coe_nnreal_eq]
      apply (ENNReal.ofReal_lt_iff_lt_toReal R.coe_nonneg (hfinite hne)).mpr
      exact (mul_lt_mul_left_of_neg (neg_lt_zero.mpr ha)).mp hlt
  · intro hp ε hε
    have hlim : Tendsto (fun R : ℝ => Real.exp (-a * R)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
    have hsmall := (tendsto_order.mp hlim).2 ε hε
    obtain ⟨R, hR, hRE⟩ := (eventually_ge_atTop (0 : ℝ)).and hsmall |>.exists
    let S : ℝ≥0 := ⟨R, hR⟩
    filter_upwards [hp S] with n hn
    rcases eq_or_ne (u n) ξ with heq | hne
    · simpa [heq] using hε
    · have hb := (hbound (u n) ξ).2
      rw [visualCost_of_ne r a hne] at hb
      rw [ENNReal.coe_nnreal_eq] at hn
      have hlt : R < (rayProduct r (u n) ξ).toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal hR (hfinite hne)).mp hn
      exact (hb.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hlt.le (neg_nonpos.mpr ha.le)))).trans_lt hRE

private theorem topology_eq_of_sequences {B : Type u}
    (t₁ t₂ : TopologicalSpace B) (hc₁ : @FirstCountableTopology B t₁)
    (hc₂ : @FirstCountableTopology B t₂)
    (h : ∀ (v : ℕ → B) (x : B),
      Tendsto v atTop (@nhds _ t₁ x) ↔ Tendsto v atTop (@nhds _ t₂ x)) : t₁ = t₂ := by
  apply le_antisymm
  · apply (continuous_id_iff_le).mp
    have hs : @SequentialSpace B t₁ := by
      let _ := t₁
      infer_instance
    exact (@continuous_iff_seqContinuous B B t₁ t₂ hs id).mpr (fun v x hv => (h v x).mp hv)
  · apply (continuous_id_iff_le).mp
    have hs : @SequentialSpace B t₂ := by
      let _ := t₂
      infer_instance
    exact (@continuous_iff_seqContinuous B B t₂ t₁ hs id).mpr (fun v x hv => (h v x).mpr hv)

/-- Every positive parameter in the exponential chain range gives a visual metric. -/
theorem visualMetric_of_exp_sq_le_two [ProperSpace X] (o : X) (hX : Hyperbolic X)
    (r : RayBoundary o → GeodesicRay o) (hr : ∀ ξ, RayBoundary.ofRay (r ξ) = ξ)
    (κ a : ℝ) (hκ : ProductInequality o κ) (ha : 0 < a)
    (hKsq : Real.exp (a * κ) ^ 2 ≤ 2) :
    ∃ m : MetricSpace (RayBoundary o), IsVisualMetric r a m := by
  obtain ⟨hG, δ, hδ⟩ := hX
  have hτ := uniformTripodFiberBound_of_uniformlySlim hG δ hδ
  have htop := rayProduct_eq_top_iff hG hτ r hr
  have hboundary (v : ℕ → RayBoundary o) (ξ : RayBoundary o) :
      Tendsto v atTop (𝓝 ξ) ↔ Tendsto (fun n => rayProduct r (v n) ξ) atTop (𝓝 ⊤) := by
    refine (EndpointSpace.ofBoundary_isEmbedding (o := o)).tendsto_nhds_iff.trans ?_
    simpa only [Function.comp_def, Sum.elim_inr, hr] using
      (EndpointSpace.tendsto_boundary_iff_product hG hτ
        (fun n => Sum.inr (r (v n))) (r ξ))

  have hfinite {ξ η : RayBoundary o} (h : ξ ≠ η) : rayProduct r ξ η ≠ ⊤ :=
    fun ht => h ((htop ξ η).mp ht)
  have hsym (ξ η : RayBoundary o) : visualCost r a ξ η = visualCost r a η ξ := by
    rcases eq_or_ne ξ η with rfl | h
    · rfl
    · rw [visualCost_of_ne r a h, visualCost_of_ne r a h.symm]
      exact congrArg (fun p : ℝ≥0∞ => Real.exp (-a * p.toReal))
        (extendedGromovProduct_comm o (.inr (r ξ)) (.inr (r η)))
  have hzero (ξ η : RayBoundary o) : visualCost r a ξ η = 0 ↔ ξ = η := by
    rcases eq_or_ne ξ η with rfl | h
    · simp [visualCost_self]
    · simp [visualCost_of_ne r a h, h, (Real.exp_pos _).ne']
  obtain ⟨m, hm⟩ := chainDistance_isMetric (visualCost r a) (Real.exp (a * κ))
    (visualCost_nonneg r a) hsym hzero (Real.one_le_exp (mul_nonneg ha.le hκ.1)) hKsq
    (visualCost_max r hfinite hκ ha)
  refine ⟨m, ?_, fun ξ η => (hm ξ η).1, ?_⟩
  · have : MetrizableSpace (EndpointSpace o) :=
      (EndpointSpace.compactHausdorffMetrizable o hG hτ).2.2
    have : MetrizableSpace (RayBoundary o) := EndpointSpace.ofBoundary_isEmbedding.metrizableSpace
    let t := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    have ht : @FirstCountableTopology (RayBoundary o) t := by
      let := m
      infer_instance
    have hb : @FirstCountableTopology (RayBoundary o) (RayBoundary.topology o) := inferInstance
    apply topology_eq_of_sequences t (RayBoundary.topology o) ht hb
    intro v ξ
    exact (metric_tendsto_iff_product r htop ha m (fun x y => (hm x y).2) v ξ).trans
      (hboundary v ξ).symm
  · intro ξ η h
    have hb := (hm ξ η).2
    rw [visualCost_of_ne r a h] at hb
    refine ⟨lt_top_iff_ne_top.mpr (hfinite h), ?_, hb.2⟩
    calc
      (1 / 2 : ℝ) * Real.exp (-a * (rayProduct r ξ η).toReal) =
          Real.exp (-a * (rayProduct r ξ η).toReal) / 2 := by ring
      _ ≤ m.toDist.dist ξ η := hb.1

/-- The admissible parameters contain a positive interval, uniformly in the choice of rays. -/
theorem exists_visualMetrics [ProperSpace X] (o : X) (hX : Hyperbolic X) :
    ∃ a₀ : ℝ, 0 < a₀ ∧
      ∀ (r : RayBoundary o → GeodesicRay o), (∀ ξ, RayBoundary.ofRay (r ξ) = ξ) →
        ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ m : MetricSpace (RayBoundary o), IsVisualMetric r a m := by
  obtain ⟨hG, δ, hδ⟩ := hX
  have hτ := uniformTripodFiberBound_of_uniformlySlim hG δ hδ
  let κ := 6 * δ
  have hκ : ProductInequality o κ := productInequality_of_uniformTripodFiberBound hG hτ o
  have hcont : Continuous (fun a : ℝ => Real.exp (a * κ) ^ 2) :=
    (Real.continuous_exp.comp (continuous_id.mul continuous_const)).pow 2
  have hlim : Tendsto (fun a : ℝ => Real.exp (a * κ) ^ 2) (𝓝 0) (𝓝 1) := by
    simpa [ContinuousAt] using hcont.continuousAt (x := (0 : ℝ))
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp
    ((tendsto_order.mp hlim).2 2 one_lt_two)
  refine ⟨ε / 2, by positivity, fun r hr a ha ha₀ => ?_⟩
  apply visualMetric_of_exp_sq_le_two o ⟨hG, δ, hδ⟩ r hr κ a hκ ha
  exact (he (show dist a 0 < ε by rw [Real.dist_0_eq_abs, abs_of_pos ha]; linarith)).le

end Geo05
