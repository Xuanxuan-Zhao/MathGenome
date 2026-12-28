import Mathlib.Tactic.LinearCombination
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.GroupIntertwining
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C06_09
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure ExpandedFA.Semigroups.Stone
open ExpandedFA.Unbounded.MeasurableSpectralCalculus MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace FourVolumeAnalysis.AN09
universe u v
variable {H₀ : Type u} {H : Type v}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem diagonal_exp (E : ProjectionValuedMeasure ℝ H) (t : ℝ) (x : H) :
    (∫ r, exponentialSymbol t r ∂E.diagonalMeasure x) =
      ⟪x, E.spectralIntegral (exponentialSymbol t) x⟫_ℂ := by
  obtain ⟨⟨a, ha⟩, hlim⟩ := (boundedIntegral E).2 _ (bounded_exponentialSymbol t)
  have hs (g : SimpleFunc ℝ ℂ) :
      (∫ r, g r ∂E.diagonalMeasure x) = ⟪x, E.simpleIntegral g x⟫_ℂ := by
    rw [g.integral_eq_sum g.integrable_of_isFiniteMeasure,
      E.simpleIntegral_apply, inner_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [inner_smul_right, ((scalarMeasures E x).2.2 _ (g.measurableSet_fiber c)).2.1,
      Complex.real_smul, mul_comm]
  have hi : Tendsto (fun n => ∫ r, a n r ∂E.diagonalMeasure x) atTop
      (𝓝 (∫ r, exponentialSymbol t r ∂E.diagonalMeasure x)) := by
    apply tendsto_integral_filter_of_norm_le_const
    · exact Eventually.of_forall fun n => (a n).measurable.aestronglyMeasurable
    · refine ⟨2, ?_⟩
      filter_upwards [Metric.tendstoUniformly_iff.mp ha 1 (by norm_num)] with n hn
      refine Eventually.of_forall fun r => ?_
      have h := dist_triangle (a n r) (exponentialSymbol t r) 0
      rw [dist_zero_right, dist_zero_right, norm_exponentialSymbol, dist_comm] at h
      linarith [hn r]
    · exact Eventually.of_forall fun r => ha.tendsto_at r
  simp only [hs] at hi
  exact tendsto_nhds_unique hi (tendsto_const_nhds.inner
    ((((ContinuousLinearMap.apply ℂ H) x).continuous.tendsto _).comp (hlim a ha)))

private theorem char_sum (E : ProjectionValuedMeasure ℝ H) (F : ProjectionValuedMeasure ℝ H₀)
    (x : H) (y : H₀) (t : ℝ) :
    charFun (E.diagonalMeasure x + F.diagonalMeasure y) t =
      ⟪x, E.spectralIntegral (exponentialSymbol t) x⟫_ℂ +
      ⟪y, F.spectralIntegral (exponentialSymbol t) y⟫_ℂ := by
  have hi (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (exponentialSymbol t) μ :=
    (integrable_const (1 : ℝ)).mono (continuous_exponentialSymbol t).aestronglyMeasurable
      (Eventually.of_forall fun r => by simp [norm_exponentialSymbol])
  have he : (fun r : ℝ => Complex.exp (t * r * Complex.I)) = exponentialSymbol t := by
    funext r
    unfold exponentialSymbol
    congr 1
    ring
  rw [charFun_apply_real, he, integral_add_measure (hi _) (hi _), diagonal_exp, diagonal_exp]

private theorem exp_flip (E : ProjectionValuedMeasure ℝ H) (t : ℝ) (x y : H) :
    ⟪x, E.spectralIntegral (exponentialSymbol t) y⟫_ℂ =
      ⟪E.spectralIntegral (exponentialSymbol (-t)) x, y⟫_ℂ := by
  have h : exponentialSymbol (-t) = star (exponentialSymbol t) := by
    funext r
    simp [exponentialSymbol, ← Complex.exp_conj]
  rw [h, E.spectralIntegral_star _ (bounded_exponentialSymbol t),
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

private theorem projection_intertwining
    (F : ProjectionValuedMeasure ℝ H₀) (E : ProjectionValuedMeasure ℝ H)
    (W : H₀ →L[ℂ] H)
    (hw : ∀ (t : ℝ) (x : H₀), E.spectralIntegral (exponentialSymbol t) (W x) =
      W (F.spectralIntegral (exponentialSymbol t) x))
    (B : Set ℝ) (hB : MeasurableSet B) (x : H₀) : E B (W x) = W (F B x) := by
  let y := E B (W x) - W (F B x)
  let z := ContinuousLinearMap.adjoint W y
  have hm : E.diagonalMeasure (W x + y) + F.diagonalMeasure (x - z) =
      E.diagonalMeasure (W x - y) + F.diagonalMeasure (x + z) := by
    apply Measure.ext_of_charFun
    funext t
    rw [char_sum, char_sum]
    have hc : ⟪W x, E.spectralIntegral (exponentialSymbol t) y⟫_ℂ =
        ⟪x, F.spectralIntegral (exponentialSymbol t) z⟫_ℂ := by
      rw [exp_flip, exp_flip F, hw, ← ContinuousLinearMap.adjoint_inner_right]
    have hd : ⟪y, E.spectralIntegral (exponentialSymbol t) (W x)⟫_ℂ =
        ⟪z, F.spectralIntegral (exponentialSymbol t) x⟫_ℂ := by
      rw [hw, ← ContinuousLinearMap.adjoint_inner_left]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, hc, hd]
    ring
  have h := congrArg (fun μ : Measure ℝ => (μ.real B : ℂ)) hm
  have diag (G : ProjectionValuedMeasure ℝ H) (v : H) :=
    ((scalarMeasures G v).2.2 B hB).2.1.symm
  have diag₀ (v : H₀) := ((scalarMeasures F v).2.2 B hB).2.1.symm
  have add (a : H) (b : H₀) : (E.diagonalMeasure a + F.diagonalMeasure b).real B =
      (E.diagonalMeasure a).real B + (F.diagonalMeasure b).real B := measureReal_add_apply
  simp only [add, Complex.ofReal_add, diag, diag₀, map_add, map_sub,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right] at h
  rw [← E.inner_left B hB (W x) y, ← F.inner_left B hB x z,
    show z = ContinuousLinearMap.adjoint W y from rfl,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left] at h
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  change ⟪y, y⟫_ℂ = 0
  have h1 : ⟪y, y⟫_ℂ = ⟪E B (W x), y⟫_ℂ - ⟪W (F B x), y⟫_ℂ := inner_sub_left _ _ _
  have h2 : ⟪y, y⟫_ℂ = ⟪y, E B (W x)⟫_ℂ - ⟪y, W (F B x)⟫_ℂ := inner_sub_right _ _ _
  linear_combination h / 4 + h1 / 2 + h2 / 2

theorem groupIntertwining : GroupIntertwiningSpec.statement.{u,v} := by
  intro H₀ H _ _ _ _ _ _ A₀ A _ _ F E hF hE W hw
  subst A₀
  subst A
  have hp := projection_intertwining F E W hw
  have hb (f : ℝ → ℂ) (hf : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable f)
      (x : H₀) : E.spectralIntegral f (W x) = W (F.spectralIntegral f x) := by
    obtain ⟨a, ha⟩ := exists_uniform_simple_approx f hf
    have he := (((ContinuousLinearMap.apply ℂ H) (W x)).continuous.tendsto _).comp
      (E.spectralIntegral_tendsto f hf a ha)
    have hfree := (((ContinuousLinearMap.apply ℂ H₀) x).continuous.tendsto _).comp
      (F.spectralIntegral_tendsto f hf a ha)
    refine tendsto_nhds_unique he (((W.continuous.tendsto _).comp hfree).congr' ?_)
    refine Eventually.of_forall fun n => ?_
    change W (F.simpleIntegral (a n) x) = E.simpleIntegral (a n) (W x)
    rw [E.simpleIntegral_apply, F.simpleIntegral_apply, map_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [map_smul, hp _ ((a n).measurableSet_fiber c)]
  refine ⟨hp, hb, ?_⟩
  intro x
  have ht := (truncationLaws F Complex.ofReal Complex.measurable_ofReal).2.2.2.2.1 x
  have hwlim : Tendsto (fun n => E.spectralIntegral (truncation Complex.ofReal n) (W x))
      atTop (𝓝 (W (pvmIntegral F Complex.ofReal x))) := by
    apply ((W.continuous.tendsto _).comp ht).congr'
    exact Eventually.of_forall fun n =>
      (hb _ (boundedMeasurable_truncation Complex.measurable_ofReal n) x).symm
  exact ⟨⟨_, hwlim⟩, hwlim.limUnder_eq⟩

end FourVolumeAnalysis.AN09
