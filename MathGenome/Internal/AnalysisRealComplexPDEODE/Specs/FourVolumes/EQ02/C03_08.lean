import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ComplexRadius
import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch06.HolomorphicDependence
import Mathlib.MeasureTheory.Integral.CircleIntegral

open Metric Set Filter Topology
open D13Unified.Ch06.HolomorphicDependence D13Unified.Ch06.HolomorphicLimits
namespace FourVolumes.EQ02.Expected

/-- The joint series uses coordinates ordered as terminal time, starting time,
initial vector and parameter. Only the local neighborhoods use basis coordinates. -/
def movingComplexTime : Prop :=
  ∀ {E P : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {U : Set (ℂ × E × P)} {f : ℂ × E × P → E} {s₀ : ℂ} {x₀ : E} {p₀ : P},
    IsOpen U → AnalyticOnNhd ℂ f U → (s₀,x₀,p₀) ∈ U →
    ∃ (n m : ℕ) (A : E ≃L[ℂ] State n) (B : P ≃L[ℂ] State m)
      (a e b c : ℝ), 0 < a ∧ 0 < e ∧ e ≤ a ∧ 0 < b ∧ 0 < c ∧
    ∃ W : ℂ → ℂ → E → P → E,
      CoordinateHolomorphicOn (movingProduct s₀ (A x₀) (B p₀) a e b c)
        (fun q => A (W (q 0) (Fin.tail q 0)
          (A.symm (stateCoordinates (Fin.tail (Fin.tail q))))
          (B.symm (parameterCoordinates (Fin.tail (Fin.tail q)))))) ∧
      ∀ s ∈ ball s₀ e, ∀ x : E, A x ∈ ball (A x₀) b →
        ∀ p : P, B p ∈ ball (B p₀) c →
        W s s x p = x ∧
        (∀ z ∈ ball s₀ a, (z,W z s x p,p) ∈ U ∧
          HasDerivAt (fun t => W t s x p) (f (z,W z s x p,p)) z) ∧
        ∀ (V : Set ℂ) (v : ℂ → E), IsOpen V → s ∈ V → v s = x →
          (∀ z ∈ V, (z,v z,p) ∈ U ∧ HasDerivAt v (f (z,v z,p)) z) →
          v =ᶠ[𝓝 s] fun z => W z s x p

def fixedComplexRadius : Prop :=
  ∀ {E P : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {U : Set (ℂ × E × P)} {f : ℂ × E × P → E} {s : ℂ} {x : E} {p : P}
    {a b M : ℝ}, IsOpen U → AnalyticOnNhd ℂ f U → 0 < a → 0 < b →
    (∀ z ∈ ball s a, ∀ y ∈ ball x b, (z,y,p) ∈ U ∧ ‖f (z,y,p)‖ ≤ M) →
    let R := if M = 0 then a else min a (b / M)
    ∃ w : ℂ → E, w s = x ∧ AnalyticOnNhd ℂ w (ball s R) ∧
      ∀ z ∈ ball s R, dist (w z) x ≤ M * dist z s ∧ w z ∈ ball x b ∧
        (z,w z,p) ∈ U ∧ HasDerivAt w (f (z,w z,p)) z

def inverseCircuit : Prop :=
  ∀ R : ℝ, 0 < R →
    (∮ z in C((0 : ℂ), R), z⁻¹) = 2 * Real.pi * Complex.I ∧
    ¬ ∃ g : ℂ → ℂ, ∀ z ∈ sphere (0 : ℂ) R, HasDerivAt g z⁻¹ z

/-- The values along the path locally come from actual primitives. -/
def primitiveContinuation : Prop :=
  ∀ R : ℝ, 0 < R → ∀ u : ℂ, ∃ v : ℝ → ℂ, v 0 = u ∧
    v (2 * Real.pi) = u + 2 * Real.pi * Complex.I ∧
    ∀ t : ℝ, ∃ g : ℂ → ℂ,
      (∀ᶠ z in 𝓝 (circleMap 0 R t), HasDerivAt g z⁻¹ z) ∧
      ∀ᶠ s in 𝓝 t, g (circleMap 0 R s) = v s

end FourVolumes.EQ02.Expected
