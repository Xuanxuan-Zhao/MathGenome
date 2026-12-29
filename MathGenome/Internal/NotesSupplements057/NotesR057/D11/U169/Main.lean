import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U169.Main
import MathGenome.Internal.RealAnalysis.D11.Ch05.NonnegativeIntegral

open MeasureTheory
open scoped ENNReal

namespace NotesR057.D11.U169

/-- R057-D11-169. Integrating one recovers the mass, including infinite mass. -/
theorem unitDensityInfiniteIntegral :
    Specs.NotesR057.D11.U169.unitDensityInfiniteIntegral := by
  have mass (ρ : Measure ℝ) :
      Specs.D11.Ch05.NonnegativeIntegral.nonnegativeIntegral_value ρ (fun _ => 1) =
        ρ Set.univ :=
    (D11.Ch05.NonnegativeIntegral.integral_eq_lintegral ρ (fun _ => 1)).trans lintegral_one
  unfold Specs.NotesR057.D11.U169.unitDensityInfiniteIntegral
  dsimp only
  refine ⟨inferInstance, Measure.AbsolutelyContinuous.refl _, measurable_const,
    fun _ => ENNReal.one_lt_top, fun E _ => ?_, (mass volume).trans Real.volume_univ⟩
  rw [mass, Measure.restrict_apply_univ]

end NotesR057.D11.U169
