import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.ODEData

namespace JointExpansions.AN15.ODE
open Set Metric
universe u

/-- Uniform spatial control on a relative product neighborhood of each point. -/
def RelativeField {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (U : Set (ℝ × E)) (F : ℝ → E → E) : Prop :=
  (∃ V : Set (ℝ × E), IsOpen V ∧ U = (Icc 0 T ×ˢ univ) ∩ V) ∧
  ContinuousOn (fun p : ℝ × E => F p.1 p.2) U ∧
  ∀ s ξ, (s, ξ) ∈ U →
    ∃ a b L : ℝ, 0 < a ∧ 0 < b ∧ 0 ≤ L ∧
      (ball s a ∩ Icc 0 T) ×ˢ ball ξ b ⊆ U ∧
      ∀ t ∈ ball s a ∩ Icc 0 T, ∀ x ∈ ball ξ b, ∀ y ∈ ball ξ b,
        ‖F t x - F t y‖ ≤ L * ‖x - y‖

/-- J is an open interval. Only its intersection with [0,T] is used.
Every competing solution on a closed prefix lies in J and agrees there. -/
def continuationExpected : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (T : ℝ) (U : Set (ℝ × E)) (F : ℝ → E → E) (x₀ : E),
    RelativeField T U F → (0, x₀) ∈ U →
    ∃ (J : Set ℝ) (x : ℝ → E), IsOpen J ∧ OrdConnected J ∧ 0 ∈ J ∧
      (∀ s ∈ Icc 0 T, s ∈ J → SolvesIVP 0 s 0 F x₀ x ∧
        ∀ t ∈ Icc 0 s, (t, x t) ∈ U) ∧
      (∀ s ∈ Icc 0 T, ∀ y, SolvesIVP 0 s 0 F x₀ y →
        (∀ t ∈ Icc 0 s, (t, y t) ∈ U) → Icc 0 s ⊆ J ∧ EqOn x y (Icc 0 s)) ∧
      (∀ K : Set (ℝ × E), IsCompact K → K ⊆ U →
        (∀ t ∈ Icc 0 T ∩ J, (t, x t) ∈ K) → T ∈ J)

end JointExpansions.AN15.ODE
