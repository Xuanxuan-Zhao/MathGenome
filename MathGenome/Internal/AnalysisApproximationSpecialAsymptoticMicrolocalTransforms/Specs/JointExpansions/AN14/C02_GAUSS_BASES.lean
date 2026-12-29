import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C02_GAUSS

noncomputable section
open Complex Set
namespace JointExpansions.AN14

def GaussBasisOn (a b c : ℂ) (D : Set ℂ) (f g : ℂ → ℂ) (W : ℂ → ℂ) : Prop :=
  (∀ z ∈ D, AnalyticAt ℂ f z ∧ gaussOperator a b c f z = 0 ∧
    AnalyticAt ℂ g z ∧ gaussOperator a b c g z = 0 ∧
    wronskian f g z = W z ∧ W z ≠ 0) ∧
  ∀ U : Set ℂ, U ⊆ D → IsOpen U → IsConnected U →
    ∀ y : ℂ → ℂ, AnalyticOnNhd ℂ y U → (∀ z ∈ U, gaussOperator a b c y z = 0) →
      ∃! p : ℂ × ℂ, EqOn y (fun z => p.1 * f z + p.2 * g z) U

namespace Specs

def gaussBasisZero : Prop := ∀ a b c : ℂ, (∀ n : ℤ, c ≠ n) →
  GaussBasisOn a b c {z | ‖z‖ < 1 ∧ z ∈ slitPlane}
    (gaussF a b c)
    (fun z => principalPower z (1-c) * gaussF (a-c+1) (b-c+1) (2-c) z)
    (fun z => (1-c) * principalPower z (-c) * principalPower (1-z) (c-a-b-1))

def gaussBasisOne : Prop := ∀ a b c : ℂ, let d := c-a-b
  (∀ n : ℤ, d ≠ n) →
  GaussBasisOn a b c {z | ‖1-z‖ < 1 ∧ 1-z ∈ slitPlane}
    (fun z => gaussF a b (1-d) (1-z))
    (fun z => principalPower (1-z) d * gaussF (c-a) (c-b) (1+d) (1-z))
    (fun z => -d * principalPower z (-c) * principalPower (1-z) (d-1))

end Specs
end JointExpansions.AN14
