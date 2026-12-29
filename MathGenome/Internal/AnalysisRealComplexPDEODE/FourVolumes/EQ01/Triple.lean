import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Triple
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Forms
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.TimeDerivative

noncomputable section
namespace FourVolumes.EQ01.Triple
open MeasureTheory

abbrev HilbertTriple := @Spec.HilbertTriple
abbrev j := @Spec.j
abbrev J := @Spec.J
abbrev HasEnergyDeriv := @Spec.HasEnergyDeriv
abbrev EnergyPair := @Spec.EnergyPair
abbrev energySpace := @Spec.energySpace
abbrev IsRepresentative := @Spec.IsRepresentative
abbrev MeasurableFamily := @Spec.MeasurableFamily
abbrev ShiftedCoercive := @Spec.ShiftedCoercive
abbrev action := @Spec.action
abbrev IsEnergySolution := @Spec.IsEnergySolution

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

@[simp] theorem j_apply (i : HilbertTriple 𝕜 V H) (h : H) (v : V) :
    j i h v = Forms.paperInner 𝕜 h (i.val v) := rfl

@[simp] theorem J_apply (i : HilbertTriple 𝕜 V H) (x v : V) :
    J i x v = Forms.paperInner 𝕜 (i.val x) (i.val v) := rfl

theorem action_ae {T : {t : ℝ // 0 < t}} {a : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜} {M : ℝ}
    (ha : MeasurableFamily T a M) :
    ∀ᵐ t ∂timeMeasure T, ∀ x y, action a M t x y = a t x y := by
  filter_upwards [ha.2] with t ht x y
  unfold action Spec.action
  rw [dif_pos ht]
  rfl

end FourVolumes.EQ01.Triple
