import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.AdjointCap
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SobolevPatch

noncomputable section
namespace FourVolumes.EQ01.CapPairing.Spec
open Spatial.Spec Symbols.Spec MeasureTheory
open P102.U4 (sobolevDerivative sobolevUnderlying)

/-- Action on the weak jet on an arbitrary neighborhood of zero. -/
def weakAction {n N m : ℕ} {Ω : Domain n} (A : Coefficients ℂ n N N m)
    (u : Fin N → W ℂ Ω m 2) (x : Space n) : Fin N → ℂ :=
  ∑ a, (A x a).mulVec (fun k => sobolevDerivative (u k)
    ⟨a.2.val, by rw [a.2.property]; exact Nat.le_of_lt_succ a.1.isLt⟩ x)

/-- The patch can be taken arbitrarily small. Local H^m solutions are
represented on any relatively compact subpatch by their W^{m,2} jets. -/
def statement : Prop :=
  ∀ {d N m : ℕ}, 0 < m → ∀ (i : Fin (d+1)) (A : Coefficients ℂ (d+1) N N m)
    (Ω : Domain (d+1)), (0 : Space (d+1)) ∈ Ω →
    (∀ a j k, AnalyticAt ℝ (fun x => A x a j k) 0) →
    Noncharacteristic A 0 (P102.U4.coordinateVector (d+1) i) →
    ∀ u : Fin N → W ℂ Ω m 2,
    (∀ᵐ x ∂domainMeasure Ω, weakAction A u x = 0) →
    (∀ᵐ x ∂domainMeasure Ω, x i < ∑ j : Fin d, (x (i.succAbove j))^2 →
      ∀ k, sobolevUnderlying (u k) x = 0) →
    ∃ V : Set (Space (d+1)), V ∈ nhds 0 ∧ V ⊆ (Ω : Set (Space (d+1))) ∧
      ∀ᵐ x ∂(domainMeasure Ω).restrict V, ∀ k, sobolevUnderlying (u k) x = 0

end FourVolumes.EQ01.CapPairing.Spec
