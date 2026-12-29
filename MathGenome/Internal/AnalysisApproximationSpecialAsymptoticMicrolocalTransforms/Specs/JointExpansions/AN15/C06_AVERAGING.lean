import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.PeriodicPrimitive
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.ODEData

namespace JointExpansions.AN15.Averaging
open Set

/-- Theorem 6.3. Time is the first argument of both fields. U is the fixed
open neighborhood of the compact slow trajectory, which can be shrunk
inside the common domain. Only continuity for each fixed parameter is needed. -/
def averagingExpected : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (P T C₀ : ℝ) (U : Set E) (f : ℝ → E → E) (d : ℝ → E → E →L[ℝ] E)
    (g : ℝ → E → ℝ → E) (Y : ℝ → E),
    0 < P → 0 ≤ T → IsOpen U → Data P U f → Joint U d → Spatial U f d →
    (∃ η G L : ℝ, 0 < η ∧ ∀ ε ∈ Ioo 0 η,
      ContinuousOn (fun p : ℝ × E => g p.1 p.2 ε) (Ici 0 ×ˢ U) ∧
      ∀ t ≥ 0, (∀ x ∈ U, ‖g t x ε‖ ≤ G) ∧
        ∀ x ∈ U, ∀ y ∈ U, ‖g t x ε - g t y ε‖ ≤ L * ‖x - y‖) →
    MapsTo Y (Icc 0 T) U → ODE.C1OnInterval 0 T Y (fun s => mean P f (Y s)) →
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ ε ∈ Ioo 0 δ, ∀ x₀ : E, ‖x₀ - Y 0‖ ≤ C₀ * ε →
      ∃ x : ℝ → E,
        ODE.SolvesIVP 0 (T / ε) 0 (fun t z => ε • f t z + ε^2 • g t z ε) x₀ x ∧
        MapsTo x (Icc 0 (T / ε)) U ∧
        ODE.uniformErrorLE 0 (T / ε) x (fun t => Y (ε*t)) (C * ε)

end JointExpansions.AN15.Averaging
