import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.InteriorH2
import Mathlib.Analysis.Calculus.FDeriv.Basic

open MeasureTheory
open scoped ENNReal

namespace Geo0701.LipschitzSobolevSpecs

open P201Specs P201Specs.InteriorH2

/-- A locally Lipschitz scalar function is differentiable almost everywhere on its open domain. -/
def aeDifferentiableStatement : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n) (u : Space n → ℝ),
    LocallyLipschitzOn (Ω : Set (Space n)) u →
    ∀ᵐ x ∂domainMeasure Ω, DifferentiableAt ℝ u x

/-- Local (H^1) membership is expressed using the Hilbert Sobolev classes. -/
def locallyH1Statement : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n) (u : Space n → ℝ),
    LocallyLipschitzOn (Ω : Set (Space n)) u → LocallyH Ω 1 u

/-- The classical coordinate derivatives are essentially bounded on each relatively compact
open subset and identify the weak derivatives of every local (H^1) representative. -/
def weakDerivativesStatement : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n) (u : Space n → ℝ),
    LocallyLipschitzOn (Ω : Set (Space n)) u →
    ∀ (V : Domain n), RelativelyCompactIn V Ω → ∀ j : Fin n,
      MemLp (fun x => fderiv ℝ u x (coordinate n j)) ∞ (domainMeasure V) ∧
      ∀ v : H ℝ V 1, (hUnderlying V 1 v : Space n → ℝ) =ᵐ[domainMeasure V] u →
        (hFirstDerivative v j : Space n → ℝ) =ᵐ[domainMeasure V]
          fun x => fderiv ℝ u x (coordinate n j)

end Geo0701.LipschitzSobolevSpecs
