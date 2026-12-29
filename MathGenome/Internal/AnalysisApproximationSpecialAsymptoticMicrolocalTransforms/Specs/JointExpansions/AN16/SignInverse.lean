import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.TemperedTransform

noncomputable section
open MeasureTheory Filter Complex
open scoped Topology
open JointExpansions.AN19
namespace JointExpansions.AN16

def signSymbol (x : E 1) : ℂ := if 0 < x 0 then 1 else if x 0 < 0 then -1 else 0

def dampedSign (ε : ℝ) (x : E 1) : ℂ :=
  (Real.exp (-ε * |x 0|) : ℂ) * signSymbol x

def excision (φ : SchwartzTests 1) (ε : ℝ) : ℂ :=
  ∫ x : E 1, if ε < |x 0| then φ x / (x 0 : ℂ) else 0

def pv (φ : SchwartzTests 1) : ℂ := limUnder (𝓝[>] (0 : ℝ)) (excision φ)

namespace SignInverse.Expected

def damped : Prop := ∀ ε : ℝ, 0 < ε → Integrable (dampedSign ε) ∧
  ∀ x : E 1, inverseFourier (dampedSign ε) x =
    I / (Real.pi : ℂ) * ((x 0 : ℂ) / ((x 0 : ℂ)^2 + (ε : ℂ)^2))

def principalValue : Prop := Continuous pv ∧
  ∀ φ : SchwartzTests 1, Tendsto (excision φ) (𝓝[>] 0) (𝓝 (pv φ))

def identity : Prop := ∃ s p : Tempered 1,
  P102.Specs.U3.TemperedFourier.Induces s signSymbol ∧
  (∀ φ, p φ = pv φ) ∧ inverseFourierDual s = (I / (Real.pi : ℂ)) • p

end SignInverse.Expected
end JointExpansions.AN16
