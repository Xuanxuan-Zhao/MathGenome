import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSquare
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MRepresent
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MGlue
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MWLower

/-! Lifting flat lower squared-distance comparison to the quadratic Wasserstein space. -/

open MeasureTheory unitInterval

namespace Geo05

universe u

open private map_probability_map from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MGlue
open private transportCost_map from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MWMetric

variable {X : Type u} [MetricSpace X]

private def timePair (s : I) (z : GeodesicPath X × X) : X × X :=
  (GeodesicPath.eval s z.1, z.2)

private theorem continuous_timePair (s : I) :
    Continuous (timePair (X := X) s) :=
  ((GeodesicPath.continuous_eval s).comp continuous_fst).prodMk continuous_snd

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

private theorem integrated_comparison (h : ReverseSquaredDistanceComparison X)
    (r : ProbabilityMeasure (GeodesicPath X × X)) (t : I) :
    (1 - (t : ℝ)) * transportCost (r.map (timePair 0)) +
        (t : ℝ) * transportCost (r.map (timePair 1)) -
        (t : ℝ) * (1 - (t : ℝ)) * transportCost (r.map (GeodesicPath.endpoints ∘ Prod.fst)) ≤
      transportCost (r.map (timePair t)) := by
  let : CompactSpace (GeodesicPath X) := MPathCompact.compactSpace
  let f (s : I) (z : GeodesicPath X × X) := dist (GeodesicPath.eval s z.1) z.2 ^ (2 : ℕ)
  let g (z : GeodesicPath X × X) :=
    dist (GeodesicPath.eval 0 z.1) (GeodesicPath.eval 1 z.1) ^ (2 : ℕ)
  have hf (s : I) : Integrable (f s) r.toMeasure :=
    (((GeodesicPath.continuous_eval s).comp continuous_fst).dist continuous_snd).pow 2
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Integrable g r.toMeasure :=
    (((GeodesicPath.continuous_eval 0).comp continuous_fst).dist
      ((GeodesicPath.continuous_eval 1).comp continuous_fst)).pow 2
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint (z : GeodesicPath X × X) :
      (1 - (t : ℝ)) * f 0 z + (t : ℝ) * f 1 z - (t : ℝ) * (1 - (t : ℝ)) * g z ≤ f t z := by
    let p := (GeodesicSegment.equivEndpointFibre
      (GeodesicPath.eval 0 z.1) (GeodesicPath.eval 1 z.1)).symm ⟨z.1, rfl⟩
    have hp : p.val t = GeodesicPath.eval t z.1 := rfl
    have hbase := h z.2 p t
    rw [hp] at hbase
    simpa only [f, g, dist_comm z.2] using hbase
  let a : ℝ := 1 - (t : ℝ)
  let b : ℝ := t
  let c : ℝ := b * a
  have hi₀ := (hf 0).const_mul a
  have hi₁ := (hf 1).const_mul b
  have hiE := hg.const_mul c
  have hi := integral_mono ((hi₀.add hi₁).sub hiE) (hf t) hpoint
  rw [integral_sub' (hi₀.add hi₁) hiE, integral_add' hi₀ hi₁,
    integral_const_mul, integral_const_mul, integral_const_mul] at hi
  rw [transportCost_map r (continuous_timePair 0).measurable,
    transportCost_map r (continuous_timePair 1).measurable,
    transportCost_map r (GeodesicPath.continuous_endpoints.comp continuous_fst).measurable,
    transportCost_map r (continuous_timePair t).measurable]
  exact hi

namespace WassersteinSpace

/-- The flat lower squared-distance comparison is preserved by quadratic transport. -/
theorem reverseSquaredDistanceComparison : Specs.MWLower.reverseSquaredDistanceComparison.{u} := by
  intro X _ _ _ _ _ hX h m hd
  change MetricSpace (WassersteinSpace X) at m
  let : MetricSpace (WassersteinSpace X) := m
  let : CompactSpace (GeodesicPath X) := MPathCompact.compactSpace
  let law := equivProbabilityMeasure X
  change ∀ a b : WassersteinSpace X, dist a b = W2 (law a) (law b) at hd
  intro z a b p t
  change WassersteinSpace X at z a b
  change @GeodesicSegment (WassersteinSpace X) m a b at p
  obtain ⟨P, hP, htime⟩ := exists_optimalDynamicalPlan hX m hd p
  change IsOptimalCoupling (law a) (law b) (endpointLaw P) at hP
  change ∀ s : I, timeMarginal s P = law (p.val s) at htime
  obtain ⟨q, hq⟩ := exists_optimalCoupling (law (p.val t)) (law z)
  obtain ⟨r, hr, hrt⟩ := exists_glued_law P (GeodesicPath.eval t) q
    (GeodesicPath.continuous_eval t).measurable (hq.1.1.trans (htime t).symm)
  change r.map (timePair t) = q at hrt
  have hcoupling (s : I) : r.map (timePair s) ∈ couplings (law (p.val s)) (law z) := by
    constructor
    · rw [map_probability_map r (continuous_timePair s).measurable measurable_fst]
      change r.map (GeodesicPath.eval s ∘ Prod.fst) = law (p.val s)
      rw [← map_probability_map r measurable_fst (GeodesicPath.continuous_eval s).measurable, hr]
      exact htime s
    · rw [map_probability_map r (continuous_timePair s).measurable measurable_snd]
      change r.map Prod.snd = law z
      rw [← show Prod.snd ∘ timePair (X := X) t = Prod.snd from rfl,
        ← map_probability_map r (continuous_timePair t).measurable measurable_snd, hrt]
      exact hq.1.2
  have h₀ := w2_sq_le_transportCost _ _ _ (hcoupling 0)
  have h₁ := w2_sq_le_transportCost _ _ _ (hcoupling 1)
  rw [p.val.source] at h₀
  rw [p.val.target] at h₁
  have he : transportCost (r.map (GeodesicPath.endpoints ∘ Prod.fst)) = W2 (law a) (law b) ^ 2 := by
    rw [← map_probability_map r measurable_fst GeodesicPath.continuous_endpoints.measurable, hr]
    exact (isOptimalCoupling_iff_cost_eq_w2_sq _ _ _ hP.1).mp hP
  have ht := (isOptimalCoupling_iff_cost_eq_w2_sq _ _ _ hq.1).mp hq
  have hi := integrated_comparison h r t
  rw [he, hrt, ht] at hi
  change (1 - (t : ℝ)) * dist z a ^ 2 + (t : ℝ) * dist z b ^ 2 -
    (t : ℝ) * (1 - (t : ℝ)) * dist a b ^ 2 ≤ dist z (p.val t) ^ 2
  rw [dist_comm z a, dist_comm z b, dist_comm z (p.val t), hd a z, hd b z, hd a b, hd (p.val t) z]
  exact (sub_le_sub_right
    (add_le_add (mul_le_mul_of_nonneg_left h₀ (one_sub_nonneg t))
      (mul_le_mul_of_nonneg_left h₁ (unitInterval.nonneg t))) _).trans hi

end WassersteinSpace

end Geo05
