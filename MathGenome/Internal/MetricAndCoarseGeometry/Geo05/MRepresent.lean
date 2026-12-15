import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MMeshCouple
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MMeshEquality
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MMeshPaths
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MPathCompact
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCompactLawLift
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MWTopology
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MRepresent

/-! Dynamical representation of Wasserstein geodesics on compact geodesic spaces. -/

open Filter MeasureTheory Set unitInterval
open scoped Topology

namespace Geo05

universe u

open private map_probability_map from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MGlue

variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

private theorem meshTime_first {n : ℕ} (hn : 0 < n) : meshTime hn 0 = 0 := by
  apply Subtype.ext
  simp [meshTime, Specs.MMeshPaths.meshTimeValue]

private theorem meshTime_final {n : ℕ} (hn : 0 < n) : meshTime hn (Fin.last n) = 1 := by
  apply Subtype.ext
  change (n : ℝ) / n = 1
  exact div_self (Nat.cast_ne_zero.mpr hn.ne')

private theorem exists_mesh_plan (hX : Geodesic X) (m : MetricSpace (WassersteinSpace X))
    (hd : ∀ a b, @dist _ m.toPseudoMetricSpace.toDist a b =
      W2 (WassersteinSpace.equivProbabilityMeasure X a)
        (WassersteinSpace.equivProbabilityMeasure X b))
    {a b} (p : @GeodesicSegment _ m a b) {n : ℕ} (hn : 0 < n) :
    ∃ P : DynamicalPlan X,
      IsOptimalDynamicalPlan (WassersteinSpace.equivProbabilityMeasure X a)
        (WassersteinSpace.equivProbabilityMeasure X b) P ∧
      ∀ i, timeMarginal (meshTime hn i) P =
        WassersteinSpace.equivProbabilityMeasure X (p.val (meshTime hn i)) := by
  let : CompactSpace (GeodesicPath X) := MPathCompact.compactSpace
  let μ (t : I) := WassersteinSpace.equivProbabilityMeasure X (p.val t)
  obtain ⟨q, hq, hlinks⟩ := exists_optimal_mesh_law n (fun i => μ (meshTime hn i))
  obtain ⟨hopt, hdist⟩ := optimal_mesh_endpoints (X := X) m hd p n hn q hq hlinks
  let F (γ : GeodesicPath X) (i : Fin (n + 1)) := GeodesicPath.eval (meshTime hn i) γ
  have hF : Continuous F := continuous_pi fun i => GeodesicPath.continuous_eval _
  have hqF : q.toMeasure (range F)ᶜ = 0 := by
    have hae : ∀ᵐ z ∂q.toMeasure, z ∈ range F := by
      filter_upwards [hdist] with z hz
      obtain ⟨γ, hγ⟩ := exists_geodesicPath_interpolating hX hn z hz
      exact ⟨γ, funext hγ⟩
    exact ae_iff.mp hae
  obtain ⟨P, hP⟩ := exists_probabilityMeasure_map_eq_of_concentrated hF q hqF
  refine ⟨P, ?_, ?_⟩
  · let E (z : Fin (n + 1) → X) := (z 0, z (Fin.last n))
    have hE : Continuous E := (continuous_apply 0).prodMk (continuous_apply (Fin.last n))
    have hEF : E ∘ F = GeodesicPath.endpoints := by
      funext γ
      change (GeodesicPath.eval (meshTime hn 0) γ,
        GeodesicPath.eval (meshTime hn (Fin.last n)) γ) = γ.endpoints
      rw [meshTime_first, meshTime_final]
      rfl
    change IsOptimalCoupling _ _ (P.map GeodesicPath.endpoints)
    rw [← hEF, ← map_probability_map P hF.measurable hE.measurable, hP]
    exact hopt
  · intro i
    change P.map ((fun z : Fin (n + 1) → X => z i) ∘ F) = μ (meshTime hn i)
    rw [← map_probability_map P hF.measurable (continuous_apply i).measurable, hP]
    exact hq i

private theorem continuous_timeMarginal (P : DynamicalPlan X) :
    Continuous fun t : I => timeMarginal t P := by
  let : CompactSpace (GeodesicPath X) := MPathCompact.compactSpace
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  have hEval : Continuous (fun z : I × GeodesicPath X => z.2.val z.1) :=
    (continuous_subtype_val.comp continuous_snd).eval continuous_fst
  have hInt := continuous_parametric_integral_of_continuous
    (μ := P.toMeasure) (f := fun t γ => f (GeodesicPath.eval t γ))
    (f.continuous.comp hEval) isCompact_univ
  convert (by simpa only [setIntegral_univ] using hInt :
    Continuous fun t : I => ∫ γ, f (GeodesicPath.eval t γ) ∂P.toMeasure) using 1
  funext t
  have he : AEMeasurable (GeodesicPath.eval t) P.toMeasure :=
    (GeodesicPath.continuous_eval t).measurable.aemeasurable
  rw [timeMarginal, ProbabilityMeasure.toMeasure_map,
    integral_map he f.continuous.aestronglyMeasurable]

private theorem dyadicIntervals_pos (k : ℕ) : 0 < (2 : ℕ) ^ k :=
  pow_pos (by decide) k

private theorem dyadic_mesh_mono {k l : ℕ} (hkl : k ≤ l) (i : Fin (2 ^ k + 1)) :
    ∃ j : Fin (2 ^ l + 1),
      meshTime (dyadicIntervals_pos _) j =
        meshTime (dyadicIntervals_pos _) i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  have hi : i.val ≤ 2 ^ k := Nat.le_of_lt_succ i.isLt
  refine ⟨⟨i.val * 2 ^ d, Nat.lt_succ_of_le ?_⟩, ?_⟩
  · rw [pow_add]
    exact Nat.mul_le_mul_right _ hi
  · apply Subtype.ext
    change ((i.val * 2 ^ d : ℕ) : ℝ) / ((2 ^ (k + d) : ℕ) : ℝ) =
      (i.val : ℝ) / ((2 ^ k : ℕ) : ℝ)
    push_cast
    rw [pow_add]
    exact mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num))

private theorem dense_dyadic_mesh :
    Dense {t : I | ∃ (k : ℕ) (i : Fin (2 ^ k + 1)),
      meshTime (dyadicIntervals_pos _) i = t} := by
  intro t
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ε) (by norm_num : (1 : ℝ) < 2)
  let n : ℕ := 2 ^ k
  have hn : 0 < n := dyadicIntervals_pos k
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hεn : 1 < ε * (n : ℝ) := by
    have h : 1 / ε < (n : ℝ) := by simpa [n] using hk
    simpa [mul_comm] using (div_lt_iff₀ hε).mp h
  let r : ℝ := (t : ℝ) * n
  have hr0 : 0 ≤ r := mul_nonneg t.property.1 hn'.le
  have hrn : r ≤ (n : ℝ) := by
    simpa [r] using mul_le_mul_of_nonneg_right t.property.2 hn'.le
  let i : Fin (n + 1) := ⟨⌊r⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hrn)⟩
  refine ⟨meshTime hn i, ⟨k, i, rfl⟩, ?_⟩
  change |(t : ℝ) - (⌊r⌋₊ : ℝ) / n| < ε
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hn').mpr (Nat.floor_le hr0)))]
  have hsub : (t : ℝ) - (⌊r⌋₊ : ℝ) / n =
      (r - (⌊r⌋₊ : ℝ)) / n := by
    rw [sub_div, show r / (n : ℝ) = (t : ℝ) by
      exact (div_eq_iff hn'.ne').mpr rfl]
  rw [hsub]
  apply (div_lt_iff₀ hn').mpr
  linarith [Nat.lt_floor_add_one r]

/-- Every Wasserstein segment on a compact geodesic base has a single optimal
dynamical plan giving all its time marginals. -/
theorem exists_optimalDynamicalPlan : Specs.MRepresent.exists_optimalDynamicalPlan.{u} := by
  intro X _ _ _ _ hX m hd a b p
  change MetricSpace (WassersteinSpace X) at m
  change WassersteinSpace X at a b
  change @GeodesicSegment (WassersteinSpace X) m a b at p
  let : MetricSpace (WassersteinSpace X) := m
  let : CompactSpace (GeodesicPath X) := MPathCompact.compactSpace
  let law := WassersteinSpace.equivProbabilityMeasure X
  change ∀ a b : WassersteinSpace X, dist a b = W2 (law a) (law b) at hd
  let μ (t : I) := law (p.val t)
  have hμ : Continuous μ :=
    (WassersteinSpace.isHomeomorph_equiv_of_dist m hd).continuous.comp p.val.continuous
  have hmesh (k : ℕ) := exists_mesh_plan hX m hd p
    (n := 2 ^ k) (dyadicIntervals_pos _)
  choose P hP using hmesh
  obtain ⟨Q, φ, hφ, hQ⟩ := CompactSpace.tendsto_subseq P
  have hdyadic (k : ℕ) (i : Fin (2 ^ k + 1)) :
      timeMarginal (meshTime (dyadicIntervals_pos _) i) Q =
        μ (meshTime (dyadicIntervals_pos _) i) := by
    let t := meshTime (dyadicIntervals_pos _) i
    have hclosed : IsClosed {R : DynamicalPlan X | timeMarginal t R = μ t} :=
      isClosed_eq (ProbabilityMeasure.continuous_map (GeodesicPath.continuous_eval t))
        continuous_const
    apply hclosed.mem_of_tendsto hQ
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop k] with j hj
    obtain ⟨i', hi'⟩ := dyadic_mesh_mono hj i
    change timeMarginal t (P (φ j)) = μ t
    simpa only [hi', t, μ] using (hP (φ j)).2 i'
  have hclosed : IsClosed {t : I | timeMarginal t Q = μ t} :=
    isClosed_eq (continuous_timeMarginal Q) hμ
  have hall (t : I) : timeMarginal t Q = μ t := by
    apply closure_minimal _ hclosed (dense_dyadic_mesh t)
    rintro _ ⟨k, i, rfl⟩
    exact hdyadic k i
  have hcost : IsClosed {R : DynamicalPlan X |
      transportCost (endpointLaw R) = optimalCost (law a) (law b)} :=
    isClosed_eq (continuous_transportCost.comp
      (ProbabilityMeasure.continuous_map GeodesicPath.continuous_endpoints)) continuous_const
  have hQcost := hcost.mem_of_tendsto hQ
    (Eventually.of_forall fun j => (hP (φ j)).1.2)
  have hends := endpointLaw_marginals Q
  have hQopt : IsOptimalDynamicalPlan (law a) (law b) Q := by
    refine ⟨⟨?_, ?_⟩, hQcost⟩
    · exact (hends.1.trans (hall 0)).trans (congrArg law p.val.source)
    · exact (hends.2.trans (hall 1)).trans (congrArg law p.val.target)
  exact ⟨Q, hQopt, hall⟩

end Geo05
