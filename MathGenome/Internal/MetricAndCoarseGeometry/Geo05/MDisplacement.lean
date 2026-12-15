import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MPathCompact
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCompactLawLift
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MWMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MDisplacement
import Batteries.Tactic.OpenPrivate

/-! Optimal endpoint couplings induce constant-speed Wasserstein segments. -/

open MeasureTheory unitInterval

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

/-- On a compact geodesic space, every optimal endpoint coupling lifts to the path space. -/
theorem exists_dynamical_lift (hX : Geodesic X) (μ₀ μ₁ : ProbabilityMeasure X)
    (q : ProbabilityMeasure (X × X)) (_hq : IsOptimalCoupling μ₀ μ₁ q) :
    ∃ plan : DynamicalPlan X, endpointLaw plan = q := by
  let : CompactSpace (GeodesicPath X) := MPathCompact.compactSpace
  exact exists_probabilityMeasure_map_eq_of_concentrated GeodesicPath.continuous_endpoints q
    (by simp [Set.range_eq_univ.mpr (MPathCompact.surjective_endpoints hX)])

private theorem timeMarginal_endpoints (μ₀ μ₁ : ProbabilityMeasure X) (plan : DynamicalPlan X)
    (hplan : IsOptimalDynamicalPlan μ₀ μ₁ plan) :
    timeMarginal 0 plan = μ₀ ∧ timeMarginal 1 plan = μ₁ := by
  change IsOptimalCoupling μ₀ μ₁ (endpointLaw plan) at hplan
  obtain ⟨h₀, h₁⟩ := endpointLaw_marginals plan
  exact ⟨h₀.symm.trans hplan.1.1, h₁.symm.trans hplan.1.2⟩

open private transportCost_map from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MWMetric

private theorem w2_timeMarginal_le (μ₀ μ₁ : ProbabilityMeasure X) (plan : DynamicalPlan X)
    (hplan : IsOptimalDynamicalPlan μ₀ μ₁ plan) (s t : I) :
    W2 (timeMarginal s plan) (timeMarginal t plan) ≤ dist s t * W2 μ₀ μ₁ := by
  let pair : GeodesicPath X → X × X := fun γ ↦ (γ.eval s, γ.eval t)
  have hpair : Measurable pair :=
    (GeodesicPath.continuous_eval s).measurable.prodMk
      (GeodesicPath.continuous_eval t).measurable
  have hcoupling : plan.map pair ∈ couplings (timeMarginal s plan) (timeMarginal t plan) := by
    constructor
    · exact ProbabilityMeasure.toMeasure_injective (Measure.map_map measurable_fst hpair)
    · exact ProbabilityMeasure.toMeasure_injective (Measure.map_map measurable_snd hpair)
  have hcost : transportCost (plan.map pair) = dist s t ^ 2 * transportCost (endpointLaw plan) := by
    rw [transportCost_map plan hpair,
      endpointLaw, transportCost_map plan GeodesicPath.continuous_endpoints.measurable,
      ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun γ ↦ by
      change dist (γ.val s) (γ.val t) ^ 2 =
        dist s t ^ 2 * dist (γ.val 0) (γ.val 1) ^ 2
      rw [γ.property, mul_pow]
  change IsOptimalCoupling μ₀ μ₁ (endpointLaw plan) at hplan
  have he := (isOptimalCoupling_iff_cost_eq_w2_sq μ₀ μ₁ (endpointLaw plan) hplan.1).mp hplan
  apply le_of_sq_le_sq _ (mul_nonneg dist_nonneg (w2_nonneg μ₀ μ₁))
  simpa only [hcost, he, mul_pow] using
    w2_sq_le_transportCost (timeMarginal s plan) (timeMarginal t plan) _ hcoupling

private theorem dist_time_of_le (s t : I) (h : (s : ℝ) ≤ (t : ℝ)) :
    dist s t = (t : ℝ) - (s : ℝ) := by
  change |(s : ℝ) - (t : ℝ)| = _
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]

/-- Every lift of an optimal endpoint coupling has constant-speed marginals. -/
theorem w2_timeMarginal_eq (μ₀ μ₁ : ProbabilityMeasure X) (plan : DynamicalPlan X)
    (hplan : IsOptimalDynamicalPlan μ₀ μ₁ plan) (s t : I) :
    W2 (timeMarginal s plan) (timeMarginal t plan) = dist s t * W2 μ₀ μ₁ := by
  have hup := w2_timeMarginal_le μ₀ μ₁ plan hplan
  obtain ⟨h₀, h₁⟩ := timeMarginal_endpoints μ₀ μ₁ plan hplan
  have hordered (a b : I) (hab : (a : ℝ) ≤ (b : ℝ)) :
      W2 (timeMarginal a plan) (timeMarginal b plan) = dist a b * W2 μ₀ μ₁ := by
    have hadd : dist (0 : I) a + dist a b + dist b (1 : I) = 1 := by
      rw [dist_time_of_le 0 a a.property.1, dist_time_of_le a b hab,
        dist_time_of_le b 1 b.property.2]
      change ((a : ℝ) - 0) + ((b : ℝ) - (a : ℝ)) + (1 - (b : ℝ)) = 1
      ring
    have htriangle : W2 μ₀ μ₁ ≤
        W2 (timeMarginal 0 plan) (timeMarginal a plan) +
        W2 (timeMarginal a plan) (timeMarginal b plan) +
        W2 (timeMarginal b plan) (timeMarginal 1 plan) := by
      rw [← h₀, ← h₁]
      linarith [w2_triangle (timeMarginal 0 plan) (timeMarginal b plan) (timeMarginal 1 plan),
        w2_triangle (timeMarginal 0 plan) (timeMarginal a plan) (timeMarginal b plan)]
    have hsum := congrArg (fun r : ℝ ↦ r * W2 μ₀ μ₁) hadd
    simp only [add_mul, one_mul] at hsum
    exact le_antisymm (hup a b) (by linarith [hup 0 a, hup b 1])
  rcases le_total (s : ℝ) (t : ℝ) with h | h
  · exact hordered s t h
  · rw [w2_comm, dist_comm]
    exact hordered t s h

/-- The canonical quadratic Wasserstein metric on a compact geodesic space is geodesic. -/
theorem WassersteinSpace.geodesic (hX : Geodesic X) : Geodesic (WassersteinSpace X) := by
  apply geodesic_iff_normalized.mpr
  intro a b
  let e := WassersteinSpace.equivProbabilityMeasure X
  obtain ⟨q, hq⟩ := exists_optimalCoupling (e a) (e b)
  obtain ⟨plan, he⟩ := exists_dynamical_lift hX (e a) (e b) q hq
  have hplan : IsOptimalDynamicalPlan (e a) (e b) plan := by
    unfold IsOptimalDynamicalPlan
    rwa [he]
  obtain ⟨h₀, h₁⟩ := timeMarginal_endpoints (e a) (e b) plan hplan
  let f : I → WassersteinSpace X := fun t ↦ e.symm (timeMarginal t plan)
  have hd (s t : I) : dist (f s) (f t) = dist s t * dist a b := by
    simpa only [f, WassersteinSpace.dist_eq_w2, Equiv.apply_symm_apply, e] using
      w2_timeMarginal_eq (e a) (e b) plan hplan s t
  have hf : Continuous f :=
    (LipschitzWith.of_dist_le_mul (K := nndist a b) (fun s t ↦ by
      rw [hd, mul_comm]
      exact le_rfl)).continuous
  have ha : f 0 = a := e.injective (by simpa only [f, Equiv.apply_symm_apply] using h₀)
  have hb : f 1 = b := e.injective (by simpa only [f, Equiv.apply_symm_apply] using h₁)
  exact ⟨⟨⟨⟨f, hf⟩, ha, hb⟩, hd⟩⟩

theorem wasserstein_geodesic (X : Type u) [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] (hX : Geodesic X) :
    ∃ m : MetricSpace (WassersteinSpace X),
      (∀ a b : WassersteinSpace X,
        @Dist.dist _ m.toPseudoMetricSpace.toDist a b =
          W2 (WassersteinSpace.equivProbabilityMeasure X a)
            (WassersteinSpace.equivProbabilityMeasure X b)) ∧
      @Geodesic (WassersteinSpace X) m :=
  ⟨WassersteinSpace.instMetricSpace, WassersteinSpace.dist_eq_w2, WassersteinSpace.geodesic hX⟩

end Geo05
