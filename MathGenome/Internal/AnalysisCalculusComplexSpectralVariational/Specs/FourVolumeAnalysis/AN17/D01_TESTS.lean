import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D01_QC_DEF
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.StrongIntegral

noncomputable section
open MeasureTheory TopologicalSpace
open VariationalNotes.Sobolev (Domain Exponent domainMeasure W1pZero gradient)

namespace FourVolumeAnalysis.AN17.TestsSpecs

def strong_continuous.{u} : Prop := StrongIntegralSpecs.integral_tendsto_of_strong.{u}
def strong_upper.{u} : Prop := StrongIntegralSpecs.integral_limsup_le_of_strong.{u}

def quasiconvex_iff_zero_tests : Prop :=
  ∀ {m n : ℕ} [NeZero m] [NeZero n] {p : Exponent} {C : ℝ} {f : Gradient m n → ℝ},
    1 < p.real → UpperSemicontinuous f → (∀ A, |f A| ≤ C * (1 + ‖A‖ ^ p.real)) →
    (QCSpecs.quasiconvexValue f ↔
      ∀ (U : Opens (Domain n)), (U : Set (Domain n)).Nonempty →
        Bornology.IsBounded (U : Set (Domain n)) →
        ∀ (A : Gradient m n) (φ : W1pZero U m p),
          let g := fun x => f (A + gradient U m p φ.val x)
          Integrable g (domainMeasure U) ∧
          f A ≤ (∫ x, g x ∂domainMeasure U) / volume.real (U : Set (Domain n)))

end FourVolumeAnalysis.AN17.TestsSpecs
