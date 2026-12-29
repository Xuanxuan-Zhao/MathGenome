import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.IntegralTriangle
import MathGenome.Internal.RealAnalysis.D11.Ch10.MinkowskiIntegral

open MeasureTheory
open scoped ENNReal
open D11.Ch05.NonnegativeIntegral D11.Ch10.LpDefinition
open D11.Ch06.ScalarIntegral D11.Ch08.Fubini
open D11.Ch04.AeCommonException D11.Ch10.MinkowskiIntegral

universe u v
namespace JointExpansions.AN13

lemma powerNorm_eq_eLpNorm {X : Type u} [MeasurableSpace X] {𝕜 : Type}
    [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (μ : Measure X) (p : ℝ) (hp : 0 < p) (f : X → 𝕜) (hf : Measurable f) :
    powerNorm μ p f = eLpNorm f (ENNReal.ofReal p) μ := by
  rw [powerNorm_lintegral μ p hp.le,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  simp only [ofReal_norm]

theorem integralTriangle : Specs.JointExpansions.AN13.integralTriangle.{u,v} := by
  intro X Y 𝕜 _ _ _ _ _ μ ν _ _ p hp A hA hfin
  have hp0 := lt_of_lt_of_le zero_lt_one hp
  have heq : nonnegativeIntegral ν (fun t => powerNorm μ p (fun x => A (x,t))) =
      ∫⁻ t, eLpNorm (fun x => A (x,t)) (ENNReal.ofReal p) μ ∂ν := by
    rw [integral_eq_lintegral]
    exact lintegral_congr fun t =>
      powerNorm_eq_eLpNorm μ p hp0 _ (hA.comp measurable_prodMk_right)
  obtain ⟨_, hi, _, _, _, hb⟩ :=
    scalar_minkowski μ ν inferInstance inferInstance p hp A hA (heq.trans_lt hfin)
  change powerNorm μ p (sectionIntegralLeft ν A) ≤
    nonnegativeIntegral ν (fun t => powerNorm μ p (fun x => A (x,t))) at hb
  have hm : Measurable (fun x => ∫ t, A (x,t) ∂ν) :=
    hA.stronglyMeasurable.integral_prod_right'.measurable
  rw [heq, sectionIntegralLeft_eq_integral ν A hA, powerNorm_eq_eLpNorm μ p hp0 _ hm] at hb
  refine ⟨?_, hb.trans_lt hfin, hb⟩
  have hi' : ∀ᵐ x ∂μ, scalarIntegrable ν (fun t => A (x,t)) :=
    (almostEverywhere_iff_native μ _).mp hi
  exact hi'.mono fun x hx =>
    (native_integrable_iff ν (fun t => A (x,t)) (hA.comp measurable_prodMk_left)).mp hx

theorem integralTriangleSup : Specs.JointExpansions.AN13.integralTriangleSup.{u,v} := by
  intro X Y 𝕜 _ _ _ _ _ _ _ ν _ A
  have hi : Integrable (fun t => A.curry t) ν :=
    A.curry.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ⟨hi, ContinuousMap.integral_apply hi, norm_integral_le_integral_norm _⟩

end JointExpansions.AN13
