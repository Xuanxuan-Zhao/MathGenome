import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.CompactAverage
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.ContinuousPart
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.WienerAverage
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.CompactIdeal
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure ExpandedFA.Semigroups.Stone
open ExpandedFA.SpectralMeasure.BorelNormSpectrum MeasureTheory Filter
open scoped InnerProductSpace
namespace FourVolumeAnalysis.AN09
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem fourierCoeff (E : ProjectionValuedMeasure ℝ H) (y x : H)
    (h : ∀ S : Set ℝ, MeasurableSet S →
      (∫ s in S, (E.coefficientMeasure y x).rnDeriv (E.coefficientMeasure y x).variation s
        ∂(E.coefficientMeasure y x).variation) = E.coefficientMeasure y x S) (t : ℝ) :
    let ν := E.coefficientMeasure y x
    ⟪y, E.spectralIntegral (exponentialSymbol t) x⟫_ℂ =
      ∫ s, exponentialSymbol t s * ν.rnDeriv ν.variation s ∂ν.variation := by
  classical
  let ν := E.coefficientMeasure y x
  let g := ν.rnDeriv ν.variation
  have hg : Integrable g ν.variation := ν.integrable_rnDeriv _
  have hs (b : SimpleFunc ℝ ℂ) : ⟪y, E.simpleIntegral b x⟫_ℂ =
      ∫ s, b s * g s ∂ν.variation := by
    let F := fun c : ℂ => (b ⁻¹' {c}).indicator (fun s => c * g s)
    have he : (fun s => b s * g s) = fun s => ∑ c ∈ b.range, F c s := by
      funext s
      simp [F, Set.indicator, b.mem_range_self, eq_comm]
    rw [he, integral_finsetSum _ (fun c _ => (hg.const_mul c).indicator (b.measurableSet_fiber c)),
      E.simpleIntegral_apply, inner_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [MeasureTheory.integral_indicator (b.measurableSet_fiber c), integral_const_mul, inner_smul_right,
      h _ (b.measurableSet_fiber c), E.coefficientMeasure_apply _ _ _ (b.measurableSet_fiber c)]
    rfl
  obtain ⟨a, ha⟩ := exists_uniform_simple_approx _ (bounded_exponentialSymbol t)
  have hA := E.spectralIntegral_tendsto _ (bounded_exponentialSymbol t) a ha
  have hAy := (((ContinuousLinearMap.apply ℂ H) x).continuous.tendsto _).comp hA
  have hi : Tendsto (fun n => ⟪y, E.simpleIntegral (a n) x⟫_ℂ) atTop
      (nhds ⟪y, E.spectralIntegral (exponentialSymbol t) x⟫_ℂ) :=
    tendsto_const_nhds.inner hAy
  simp only [hs] at hi
  apply tendsto_nhds_unique hi
  apply tendsto_integral_filter_of_dominated_convergence (fun s => 2 * ‖g s‖)
  · exact Eventually.of_forall fun n =>
      ((a n).measurable.stronglyMeasurable.aestronglyMeasurable).mul hg.aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformly_iff.mp ha 1 one_pos] with n hn
    refine Eventually.of_forall fun s => ?_
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hd := hn s
    rw [dist_comm] at hd
    have ht := dist_triangle (a n s) (exponentialSymbol t s) 0
    rw [dist_zero_right, dist_zero_right, norm_exponentialSymbol] at ht
    linarith
  · exact hg.norm.const_mul _
  · exact Eventually.of_forall fun s => (ha.tendsto_at s).mul tendsto_const_nhds

private theorem finiteAverage (U : UnitaryGroup H) (x : H)
    (hc : ∀ y : H, Tendsto (fun T : ℝ =>
      (∫ t in Set.Ioc 0 T, ‖⟪y, U.operators (-t) x⟫_ℂ‖ ^ 2) / T) atTop (nhds 0))
    (S : H →L[ℂ] H) [FiniteDimensional ℂ (LinearMap.range S.toLinearMap)] :
    Tendsto (fun T : ℝ =>
      (∫ t in Set.Ioc 0 T, ‖S (U.operators (-t) x)‖ ^ 2) / T) atTop (nhds 0) := by
  classical
  let V := LinearMap.range S.toLinearMap
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  let b := stdOrthonormalBasis ℂ V
  let y := fun i => ContinuousLinearMap.adjoint S.rangeRestrict (b i)
  let f := fun i (t : ℝ) => ‖⟪y i, U.operators (-t) x⟫_ℂ‖ ^ 2
  have hf (i) : Continuous (f i) :=
    (continuous_const.inner ((U.continuous_orbit x).comp continuous_neg)).norm.pow 2
  have he (t : ℝ) : ‖S (U.operators (-t) x)‖ ^ 2 = ∑ i, f i t := by
    simp only [f, y, ContinuousLinearMap.adjoint_inner_left]
    exact (b.sum_sq_norm_inner_right (S.rangeRestrict (U.operators (-t) x))).symm
  simp_rw [he, integral_finsetSum _ (fun i _ => (hf i).integrableOn_Ioc), Finset.sum_div]
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ (fun i _ => hc (y i)))

private theorem extendAverage (U : UnitaryGroup H) (x : H)
    (hc : ∀ y : H, Tendsto (fun T : ℝ =>
      (∫ t in Set.Ioc 0 T, ‖⟪y, U.operators (-t) x⟫_ℂ‖ ^ 2) / T) atTop (nhds 0))
    (K : H →L[ℂ] H) (hk : IsCompactOperator K) :
    Tendsto (fun T : ℝ =>
      (∫ t in Set.Ioc 0 T, ‖K (U.operators (-t) x)‖ ^ 2) / T) atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ho : IsOpen {S : H →L[ℂ] H | 2 * (‖K - S‖ * ‖x‖) ^ 2 < ε / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨S, hS, hfin⟩ := (mem_closure_iff.mp (compact_approximation K hk)) _
    ho (by simp [hε])
  change 2 * (‖K - S‖ * ‖x‖) ^ 2 < ε / 2 at hS
  change FiniteDimensional ℂ (LinearMap.range S.toLinearMap) at hfin
  let f := fun (R : H →L[ℂ] H) (t : ℝ) => ‖R (U.operators (-t) x)‖ ^ 2
  have hf (R) : Continuous (f R) :=
    (R.continuous.comp ((U.continuous_orbit x).comp continuous_neg)).norm.pow _
  have hs := finiteAverage U x hc S
  filter_upwards [hs.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)),
    eventually_gt_atTop (0 : ℝ)] with T ht hT
  change (∫ t in Set.Ioc 0 T, f S t) / T < ε / 4 at ht
  change dist ((∫ t in Set.Ioc 0 T, f K t) / T) 0 < ε
  have hn : 0 ≤ ∫ t in Set.Ioc 0 T, f K t :=
    integral_nonneg fun t => sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hn hT.le), div_lt_iff₀ hT]
  rw [div_lt_iff₀ hT] at ht
  let c := 2 * (‖K - S‖ * ‖x‖) ^ 2
  have hb : f K ≤ fun t => c + 2 * f S t := by
    intro t
    let z := U.operators (-t) x
    have hd := (K - S).le_opNorm z
    rw [sub_apply, show ‖z‖ = ‖x‖ from (U.operators (-t)).norm_map x] at hd
    have hl := (norm_le_norm_sub_add (K z) (S z)).trans (add_le_add_left hd _)
    change ‖K z‖ ^ 2 ≤ 2 * (‖K - S‖ * ‖x‖) ^ 2 + 2 * ‖S z‖ ^ 2
    nlinarith [sq_le_sq₀ (norm_nonneg (K z)) (by positivity : 0 ≤ ‖K - S‖ * ‖x‖ + ‖S z‖)
      |>.mpr hl, sq_nonneg (‖K - S‖ * ‖x‖ - ‖S z‖)]
  have hi : IntegrableOn (fun t => 2 * f S t) (Set.Ioc 0 T) :=
    (hf S).integrableOn_Ioc.const_mul _
  have hj : IntegrableOn (fun _ => c) (Set.Ioc 0 T) := continuous_const.integrableOn_Ioc
  apply lt_of_le_of_lt (integral_mono (hf K).integrableOn_Ioc (hj.add hi) hb)
  simp only [Pi.add_apply]
  rw [integral_add hj hi, setIntegral_const, integral_const_mul, Real.volume_real_Ioc,
    sub_zero, max_eq_left hT.le, smul_eq_mul]
  change c < ε / 2 at hS
  linarith [mul_lt_mul_of_pos_left hS hT]

private theorem singletonObservation (E : ProjectionValuedMeasure ℝ H)
    (r : ℝ) (x : H) (t : ℝ) :
    ‖(Submodule.span ℂ {E {r} x}).starProjection
      (E.spectralIntegral (exponentialSymbol t) x)‖ = ‖E {r} x‖ := by
  classical
  let v := E {r} x
  let V := Submodule.span ℂ {v}
  let R := E.spectralIntegral (exponentialSymbol t)
  have hr := measurableSet_singleton r
  have he : E {r} * R = exponentialSymbol t r • E {r} := by
    let b := ({r} : Set ℝ).indicator (fun _ => (1 : ℂ))
    have hb : BM b := bounded_indicator _ hr (bounded_const _)
    have hmul : b * exponentialSymbol t = exponentialSymbol t r • b := by
      funext s
      by_cases hs : s = r
      · subst s
        simp [b]
      · simp [b, hs]
    unfold R
    rw [← integral_indicator_one E _ hr, ← E.spectralIntegral_mul _ _ hb
      (bounded_exponentialSymbol t), hmul, E.spectralIntegral_smul _ _ hb]
  have hv : E {r} v = v :=
    congrArg (fun T : H →L[ℂ] H => T x) (E.idempotent _ hr)
  have hp : V.starProjection (R x) = V.starProjection (E {r} (R x)) := by
    unfold V
    rw [Submodule.starProjection_singleton, Submodule.starProjection_singleton,
      ← E.inner_left _ hr, hv]
  have hx : E {r} (R x) = exponentialSymbol t r • v :=
    congrArg (fun T : H →L[ℂ] H => T x) he
  change ‖V.starProjection (R x)‖ = ‖v‖
  rw [hp, hx, map_smul, Submodule.starProjection_eq_self_iff.mpr
    (show v ∈ V from Submodule.subset_span (Set.mem_singleton v)), norm_smul,
    norm_exponentialSymbol, one_mul]

theorem compactAverage : CompactAverageSpec.{u} := by
  intro H _ _ _ A ha U hu x
  obtain ⟨E, he, hU⟩ := hu
  have hu' (t : ℝ) : U.operators t x = E.spectralIntegral (exponentialSymbol t) x :=
    congrArg (fun T : H →L[ℂ] H => T x) (hU t)
  obtain ⟨crit, _, coeff⟩ := continuousPartProjections A ha E he
  constructor
  · intro hx K hk
    apply extendAverage U x _ K hk
    intro y
    have := (coeff x hx y).2.1
    obtain ⟨hr, ht⟩ := wienerAverage (E.coefficientMeasure y x) (fun s => measure_singleton s)
    have hf (t s : ℝ) : exponentialSymbol (-t) s =
        Complex.exp (↑t * (-(s : ℂ) * Complex.I)) := by
      unfold exponentialSymbol
      rw [Complex.ofReal_neg]
      congr 1
      ring
    simp_rw [hu', fourierCoeff E y x hr, hf]
    exact ht
  · intro h
    apply (crit x).mpr
    intro r
    let V := Submodule.span ℂ {E {r} x}
    have hk : IsCompactOperator V.starProjection :=
      (isCompactOperator_of_locallyCompactSpace_dom V.orthogonalProjectionOnto).clm_comp V.subtypeL
    have ht := h V.starProjection hk
    have hn (t : ℝ) : ‖V.starProjection (U.operators (-t) x)‖ = ‖E {r} x‖ := by
      rw [hu']
      exact singletonObservation E r x _
    simp_rw [hn, setIntegral_const, Real.volume_real_Ioc, sub_zero, smul_eq_mul] at ht
    have hz : ‖E {r} x‖ ^ 2 = 0 := by
      apply tendsto_nhds_unique _ ht
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [max_eq_left hT.le, mul_div_cancel_left₀ _ hT.ne']
    simpa using hz

end FourVolumeAnalysis.AN09
