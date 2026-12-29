import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.InverseTest
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C02_04

noncomputable section
open MeasureTheory P201Specs P201Specs.NormalTrace
namespace FourVolumes.EQ01.C02_08.Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

/-- The two Sobolev classes represent the same test. The H¹ classes
of its derivatives give the normal derivative by the physical trace. -/
def Solution {m : ℕ} {Ω : Domain (m+1)} {h : IsBoundedLipschitzOpen Ω}
    (D : TraceData Ω h) (ν : Space (m+1) → Space (m+1))
    (f : Lp ℝ Ω 2) (g : Trace.BoundaryL2 Ω) (u : Lp ℝ Ω 2) : Prop :=
  ∀ (v : H10 ℝ Ω) (w : H ℝ Ω 2), hUnderlying Ω 2 w = hZeroUnderlying Ω v →
    ∀ q, HasLaplacian Ω v.val (-q) →
    ∀ V : Fin (m+1) → H ℝ Ω 1, (∀ i, hUnderlying Ω 1 (V i) = hFirstDerivative v.val i) →
      inner ℝ u q = inner ℝ f (hZeroUnderlying Ω v) -
        ∫ x, g x * (∑ i, Trace.inclusion Ω h (D.trace (V i)) x * ν x i) ∂boundaryMeasure Ω

def transposition : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m+1)),
    Bornology.IsBounded (Ω : Set (Space (m+1))) → HasCkBoundary Ω 2 →
    ∃ (h : IsBoundedLipschitzOpen Ω) (D : TraceData Ω h)
      (ν : Space (m+1) → Space (m+1)), SmoothFlux.IsGeometricNormalField Ω ν ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (f : Lp ℝ Ω 2) (g : Trace.BoundaryL2 Ω),
        ∃ u, Solution D ν f g u ∧ (∀ z, Solution D ν f g z → z = u) ∧
          ‖u‖ ≤ C * (‖f‖ + ‖g‖) ∧
          ∀ a : H ℝ Ω 1, HasLaplacian Ω a (-f) →
            Trace.inclusion Ω h (D.trace a) = g → hUnderlying Ω 1 a = u

end FourVolumes.EQ01.C02_08.Spec
