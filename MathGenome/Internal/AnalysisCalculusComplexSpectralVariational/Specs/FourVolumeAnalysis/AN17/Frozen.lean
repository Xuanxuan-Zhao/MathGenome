import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Fields
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.WeakConvex
import Mathlib.Analysis.Convex.Function

open MeasureTheory VariationalNotes.Existence.Specs
namespace FourVolumeAnalysis.AN17.FrozenSpecs

/-- Freezing the state needs no Lipschitz estimate in the state variable. -/
def frozenEnergy : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m d : ℕ} {p : ℝ} (_hp : 1 < p)
    {F : Integrand Ω m d} {g : Ω → ℝ},
    IsCaratheodory μ F → Integrable g μ →
    (∀ᵐ x ∂μ, ∀ s A, -g x ≤ F x s A) →
    (∀ᵐ x ∂μ, ∀ s, ConvexOn ℝ Set.univ (F x s)) →
    ∀ u : StateLp μ p m,
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr _hp.le⟩
    let J := fieldEnergy (d := d) μ F u
    Convex ℝ {z : GradientLp μ p m d × ℝ | J z.1 ≤ (z.2 : EReal)} ∧
      LowerSemicontinuous J ∧
      @LowerSemicontinuous _ EReal (weakTopology (GradientLp μ p m d)) _ J

end FourVolumeAnalysis.AN17.FrozenSpecs
