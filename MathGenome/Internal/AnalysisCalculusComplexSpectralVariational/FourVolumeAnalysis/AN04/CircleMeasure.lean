import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.CircleMeasure
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D01_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.PositiveHarmonic

noncomputable section
open MeasureTheory ExpandedFA.PartIV.PositiveHarmonic
open scoped Real ENNReal
namespace FourVolumeAnalysis.AN04.CircleMeasure

def circleEquiv : CircleMeasureSpec.circleEquivType := CircleMeasureSpec.circleEquiv
def P : CircleMeasureSpec.PType := CircleMeasureSpec.P

theorem coe_circleEquiv :
    ∀ t, (circleEquiv t : ℂ) = Hardy.η t := by
  intro t
  simp [circleEquiv, CircleMeasureSpec.circleEquiv, AddCircle.homeomorphCircle_apply,
    Hardy.η, HardySpec.η]

theorem circleEquiv_real :
    ∀ θ : ℝ, circleEquiv θ = Circle.exp θ := by
  intro θ
  simp [circleEquiv, CircleMeasureSpec.circleEquiv, AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_apply_mk]

theorem preserving :
    MeasurePreserving circleEquiv Hardy.dm circleHaar := by
  refine ⟨circleEquiv.continuous.measurable, ?_⟩
  rw [circleHaar_eq_map]
  exact congrArg (fun e => Measure.map e Hardy.dm)
    (funext fun t => AddCircle.homeomorphCircle_apply _ t)

theorem probability :
    IsProbabilityMeasure circleHaar := by
  exact circleHaar_probability

theorem integral_comp :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Circle → E),
    (∫ t, f (circleEquiv t) ∂Hardy.dm) = ∫ ζ, f ζ ∂circleHaar := by
  intro E _ _ f
  exact preserving.integral_comp circleEquiv.measurableEmbedding f

theorem integral_angle :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Circle → E),
    (∫ ζ, f ζ ∂circleHaar) = (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..2 * π, f (Circle.exp θ) := by
  intro E _ _ f
  rw [← integral_comp, Hardy.dm, HardySpec.dm, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * π) 0]
  simp only [zero_add, circleEquiv_real]

theorem ae_eq_iff :
    ∀ {E : Type} (f g : Circle → E),
    f ∘ circleEquiv =ᵐ[Hardy.dm] g ∘ circleEquiv ↔ f =ᵐ[circleHaar] g := by
  intro E f g
  change (∀ᵐ t ∂Hardy.dm, f (circleEquiv t) = g (circleEquiv t)) ↔
    ∀ᵐ ζ ∂circleHaar, f ζ = g ζ
  rw [← preserving.map_eq, circleEquiv.measurableEmbedding.ae_map_iff]

theorem norm_comp :
    ∀ {E : Type} [NormedAddCommGroup E] (p : ℝ≥0∞) (f : Circle → E),
    eLpNorm (f ∘ circleEquiv) p Hardy.dm = eLpNorm f p circleHaar := by
  intro E _ p f
  rw [← preserving.map_eq, circleEquiv.measurableEmbedding.eLpNorm_map_measure]

theorem P_pos :
    ∀ {z : ℂ}, ‖z‖ < 1 → ∀ η : Circle, 0 < P z η := by
  intro z hz η
  exact circlePoissonKernel_pos hz η

theorem integral_P :
    ∀ {z : ℂ}, ‖z‖ < 1 → (∫ η, P z η ∂circleHaar) = 1 := by
  intro z hz
  exact haar_normalization.2.2 z hz

theorem integral_P_radial :
    ∀ {r : ℝ}, 0 ≤ r → r < 1 → ∀ η : Circle,
    (∫ ζ : Circle, P ((r : ℂ) * ζ) η ∂circleHaar) = 1 := by
  intro r hr hr' η
  change (∫ ζ : Circle, circlePoissonKernel ((r : ℂ) * ζ) η ∂circleHaar) = 1
  simp_rw [fun ζ => circlePoissonKernel_symm r ζ η]
  exact haar_normalization.2.2 _ (by simpa [unitDisk, norm_mul, abs_of_nonneg hr] using hr')

end FourVolumeAnalysis.AN04.CircleMeasure
