import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSeries
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Basic

/-! The logarithm comparisons used in Appendix B. -/

namespace OrdinaryV89.SexticLogBridgeSpec

open Filter
open scoped Topology

/-- The formal logarithm gives the Taylor expansion at zero of any holomorphic
logarithm of the series sum normalized to vanish at zero. -/
def hasFPowerSeriesAt_formalLogType : Prop :=
  ∀ (A : PowerSeries ℂ) (hA : PowerSeries.constantCoeff A = 1) (F g : ℂ → ℂ),
    HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ (fun n =>
      PowerSeries.coeff n A)) 0 →
    AnalyticAt ℂ g 0 →
    g 0 = 0 →
    (fun z => Complex.exp (g z)) =ᶠ[𝓝 0] F →
    HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ (fun n =>
      PowerSeries.coeff n (SexticSeriesSpec.formalLog A hA))) 0

/-- Agreement through degree `m` passes to the formal logarithms. -/
def coeff_formalLog_congrType : Prop :=
  ∀ (A B : PowerSeries ℂ) (hA : PowerSeries.constantCoeff A = 1)
    (hB : PowerSeries.constantCoeff B = 1) (m : ℕ),
    (∀ n ≤ m, PowerSeries.coeff n A = PowerSeries.coeff n B) →
    ∀ n ≤ m, PowerSeries.coeff n (SexticSeriesSpec.formalLog A hA) =
      PowerSeries.coeff n (SexticSeriesSpec.formalLog B hB)

/-- The logarithm of the polynomial truncation has the original coefficients
through the last retained degree. -/
def coeff_formalLog_truncLeType : Prop :=
  ∀ (A : PowerSeries ℂ) (hA : PowerSeries.constantCoeff A = 1) (m : ℕ)
    (hP : PowerSeries.constantCoeff (↑(SexticSeriesSpec.truncLe m A) : PowerSeries ℂ) = 1),
    ∀ n ≤ m,
      PowerSeries.coeff n (SexticSeriesSpec.formalLog
        (↑(SexticSeriesSpec.truncLe m A) : PowerSeries ℂ) hP) =
      PowerSeries.coeff n (SexticSeriesSpec.formalLog A hA)

end OrdinaryV89.SexticLogBridgeSpec
