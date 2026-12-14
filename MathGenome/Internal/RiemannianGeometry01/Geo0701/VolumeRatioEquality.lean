import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.VolumeRatioEquality
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0511
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelIdentities
import MathGenome.Internal.RiemannianGeometry01.Geo0701.WeightedEquality

set_option autoImplicit false

open scoped Topology

namespace Geo0701

open Filter MeasureTheory Set
open P202.PolarComparisonData P202.PolarIntegrationData P202.BishopGromovData
open P202.ConstantCurvaturePolarData P202.Geometry

universe u

theorem volumeRatioEquality : Geo0701Specs.VolumeRatioEquality.volumeRatioEqualityType.{u} := by
  intro n M _ _ S g hn hc C hC R hR k hk V hV p r₀ r hr₀ hlt hr heq
  obtain ⟨F, hF⟩ := ExponentialNormalCoordinates.family_exists S C
  let a := BishopGromov.sphericalAverage g F p k
  let w : ℝ → ℝ := fun t => s k t ^ (n - 1)
  have hsub : Ioo 0 r ⊆ comparisonInterval k := BishopGromov.comparison_down hr
  have hr₀' : r₀ ∈ comparisonInterval k := hsub ⟨hr₀, hlt⟩
  have haMeas : Measurable ((Ioo 0 r).domRestrict a) :=
    (BishopGromov.sphericalAverage_measurable g hn hc C hC R hR k F hF p).comp
      measurable_subtype_coe
  have haBounds (t : ℝ) (ht : t ∈ Ioo 0 r) : a t ∈ Icc 0 1 :=
    BishopGromov.sphericalAverage_bounds g hn hc C hC R hR k hk F hF p t (hsub ht)
  have haAnti : AntitoneOn a (Ioo 0 r) :=
    (BishopGromov.sphericalAverage_antitone g hn hc C hC R hR k hk F hF p).mono hsub
  have haLimit : Tendsto a (𝓝[Ioo 0 r] 0) (𝓝 1) :=
    (BishopGromov.sphericalAverage_initial_limit g hn hc C hC R hR k hk F hF p).mono_left
      (nhdsWithin_mono _ Ioo_subset_Ioi_self)
  have hw : ContinuousOn w (Icc 0 r) :=
    ((ModelIdentities.contDiff_s k).continuous.pow (n - 1)).continuousOn
  have hwPos (t : ℝ) (ht : t ∈ Ioo 0 r) : 0 < w t :=
    pow_pos (ModelIdentities.s_pos (hsub ht)) _
  have hmodel (x : ℝ) (hx : x ∈ comparisonInterval k) :=
    C0511.model_volume_formula hn hV x hx.1 (fun h => (hx.2 h).le)
  have hratio (x : ℝ) (hx : x ∈ comparisonInterval k) :
      volumeRatio g p V x =
        (∫ t in (0 : ℝ)..x, a t * w t) / (∫ t in (0 : ℝ)..x, w t) := by
    unfold volumeRatio
    rw [BishopGromov.ball_real_integral g hn hc C hC R hR k hk F hF p
      PolarVolumeIntegration.ball_integral x hx, (hmodel x hx).1]
    exact mul_div_mul_left _ _ (BishopGromov.omega_pos g hn p).ne'
  rw [hratio r₀ hr₀', hratio r hr] at heq
  have hOne : volumeRatio g p V r = 1 := by
    rw [hratio r hr]
    exact (weightedMeanEquality a w r₀ r hr₀ hlt haMeas haBounds haAnti haLimit
      hw hwPos heq).2
  have hReal : (ballVolume g p r).toReal = (V r).toReal := by
    change (ballVolume g p r).toReal / (V r).toReal = 1 at hOne
    exact (div_eq_one_iff_eq ((hmodel r hr).2.1.ne')).mp hOne
  have hFinite := PolarVolumeIntegration.ball_volume_finite S g hc p r
  rw [← ENNReal.ofReal_toReal hFinite.ne, hReal, ENNReal.ofReal_toReal (hmodel r hr).2.2.ne]

end Geo0701
