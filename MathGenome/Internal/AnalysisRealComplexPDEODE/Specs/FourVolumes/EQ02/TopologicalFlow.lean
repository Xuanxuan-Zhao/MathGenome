import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Canonical
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C02_08

noncomputable section
open Set Filter Topology D13Unified
namespace FourVolumes.EQ02

def cubicODE : AutonomousODE ℝ where
  domain := univ
  isOpen_domain := isOpen_univ
  field := fun x => x.val ^ 3
  continuous_field := continuous_subtype_val.pow 3

namespace FlowTypes
universe u

def flow : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ODE E), TwoSidedLocalUniqueness F.domain F.eval →
    ∀ t s : ℝ, IsOpen (odeSurvivingStates F t s) ∧
    (∃ e : odeSurvivingStates F t s ≃ₜ odeSurvivingStates F s t,
      (∀ x, (e x).val = odeTimeMap F t s x.val) ∧
      (∀ y, (e.symm y).val = odeTimeMap F s t y.val)) ∧
    ∀ x ∈ odeSurvivingStates F t s, ∀ r, x ∈ odeSurvivingStates F r s →
      odeTimeMap F r s x ∈ odeSurvivingStates F t r ∧
      odeTimeMap F t r (odeTimeMap F r s x) = odeTimeMap F t s x

def shift : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : AutonomousODE E), TwoSidedLocalUniqueness F.toODE.domain F.toODE.eval →
    ∀ x ∈ F.domain, ∀ s ∈ autonomousInterval F x,
      autonomousTimeMap F s x ∈ F.domain ∧
      autonomousInterval F (autonomousTimeMap F s x) =
        {t | s + t ∈ autonomousInterval F x} ∧
      ∀ t, s + t ∈ autonomousInterval F x →
        autonomousTimeMap F t (autonomousTimeMap F s x) = autonomousTimeMap F (s+t) x

def cubic : Prop :=
  TwoSidedLocalUniqueness cubicODE.toODE.domain cubicODE.toODE.eval ∧
  (∀ x : ℝ, autonomousInterval cubicODE x = {t | 2*t*x^2 < 1} ∧
    (∀ t, 2*t*x^2 < 1 → autonomousTimeMap cubicODE t x = x / Real.sqrt (1-2*t*x^2)) ∧
    (∀ b, 2*b*x^2 = 1 →
      Tendsto (fun t => |autonomousTimeMap cubicODE t x|) (𝓝[<] b) atTop)) ∧
  ∀ t : ℝ, 0 < t →
    let A := Ioo (-(1 / Real.sqrt (2*t))) (1 / Real.sqrt (2*t))
    autonomousSurvivors cubicODE t = A ∧ autonomousSurvivors cubicODE (-t) = univ ∧
    autonomousTimeMap cubicODE t '' A = univ ∧ autonomousTimeMap cubicODE (-t) '' univ = A

end FlowTypes
end FourVolumes.EQ02
