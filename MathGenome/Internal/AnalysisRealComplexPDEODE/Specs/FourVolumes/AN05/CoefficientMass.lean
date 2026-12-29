import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.StrongCone
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PositiveMeasure

open MeasureTheory TopologicalSpace
open scoped ENNReal
namespace FourVolumes.AN05.Expected

/-- The variation on an arbitrary Borel set is the supremum over all
relatively compact open restrictions. We also record the localized bound. -/
def coefficientMass : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ p ≤ n, ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Opens (Cn n)} (T : Current Ω), PositiveCurrent p T →
      ∃ (τ : Measure (Cn n)) (μ : CoordForm n (ComplexRestrictions Ω)),
        IsTraceMeasure p T τ ∧ RepresentsCurrent μ T ∧ HasBidegree p p μ ∧
        ∀ I J E, MeasurableSet E →
          (⨆ U : LocalOpen Ω, (μ I J U).variation E) ≤ ENNReal.ofReal C * τ E ∧
          ∀ U : LocalOpen Ω, (μ I J U).variation E ≤
            ENNReal.ofReal C * τ (E ∩ (U.val : Set _))

def zeroOfZeroTrace : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Opens (Cn n)} {p : ℕ} {T : Current Ω},
    PositiveCurrent p T → (∀ f, traceAction p T f = 0) → T = 0

def borelMultiplication : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Opens (Cn n)} {p : ℕ} {T : Current Ω},
    PositiveCurrent p T → ∀ u, LocallyBoundedBorel Ω u →
      ∃ S : Current Ω, IsBorelProduct u T S ∧ CurrentDegree p p S ∧
        ((∀ z ∈ Ω, (u z).im = 0 ∧ 0 ≤ (u z).re) → PositiveCurrent p S)

end FourVolumes.AN05.Expected
