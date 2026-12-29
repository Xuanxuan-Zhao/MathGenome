import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.PoleData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.HamiltonianI
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.TauPrimitive
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D02_PAINLEVE_PROPERTY

open Filter Topology
namespace JointExpansions.AN14.Painleve.Spec

noncomputable def energyAlongI (q : ℂ → ℂ) (t : ℂ) : ℂ :=
  Specs.JointExpansions.AN14.hamiltonianI t (q t) (deriv q t)

def localI : Prop :=
  ∀ (p : Parameters) (a : ℂ) (q : ℂ → ℂ), MeromorphicSolutionAt .I p a q →
    let H := energyAlongI q
    MeromorphicAt H a ∧
    (AnalyticAt ℂ q a → HasDerivAt H (-q a) a) ∧
    (∀ᶠ t in 𝓝[≠] a, HasDerivAt H (-q t) t) ∧
    (¬ RegularGerm H a ↔ meromorphicOrderAt q a < 0) ∧
    (meromorphicOrderAt q a < 0 →
      (∃ c, PoleExpansion q a c) ∧ meromorphicOrderAt H a = -1 ∧
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ H =ᶠ[𝓝[≠] a] fun t => (t-a)⁻¹ + g t)

def planeTauI (q : ℂ → ℂ) : Prop :=
  ∃ f, EntireTau (energyAlongI q) f ∧
    (∀ a, f a = 0 ↔ meromorphicOrderAt q a < 0) ∧
    (∀ a, f a = 0 → deriv f a ≠ 0) ∧
    ∀ g : ℂ → ℂ, Differentiable ℂ g → (∃ z, g z ≠ 0) →
      (∃ b, (fun t => deriv g t / g t) =ᶠ[𝓝[≠] b] energyAlongI q) →
      ∃ c : ℂ, c ≠ 0 ∧ ∀ z, g z = c * f z

def p1Tau : Prop :=
  localI ∧ realizePole ∧
  (∀ (p : Parameters) (q : ℂ → ℂ), (∀ a, MeromorphicSolutionAt .I p a q) → planeTauI q) ∧
  ∀ (p : Parameters) (b : ℂ) (y : ℂ → ℂ), RegularAt .I p b y →
    ∃ q, q =ᶠ[𝓝 b] y ∧ (∀ a, MeromorphicSolutionAt .I p a q) ∧ planeTauI q

end JointExpansions.AN14.Painleve.Spec
