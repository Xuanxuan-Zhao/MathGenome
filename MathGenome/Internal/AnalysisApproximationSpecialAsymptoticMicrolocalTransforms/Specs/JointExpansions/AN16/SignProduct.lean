import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.SignInverse

noncomputable section
open MeasureTheory Filter Complex
open scoped Topology
open JointExpansions.AN19
namespace JointExpansions.AN16.SignProduct

def plane (x y : ℝ) : E 2 := !₂[x,y]

def symbol (z : E 2) : ℂ :=
  signSymbol (!₂[z 0]) * signSymbol (!₂[z 1])

def regularized (ε : ℝ) (z : E 2) : ℂ :=
  dampedSign ε (!₂[z 0]) * dampedSign ε (!₂[z 1])

/-- Principal value in reflected coordinates, integrating over both half-lines. -/
def reflectedPV (f : ℝ → ℂ) : ℂ :=
  (∫ x, (f x - f (-x)) / (x : ℂ)) / 2

def tensorPV (φ : SchwartzTests 2) : ℂ :=
  reflectedPV fun x => reflectedPV fun y => φ (plane x y)

def quotient (φ : SchwartzTests 2) (p : ℝ × ℝ) : ℂ :=
  ((φ (plane p.1 p.2) - φ (plane p.1 (-p.2))) -
   (φ (plane (-p.1) p.2) - φ (plane (-p.1) (-p.2)))) / ((p.1 : ℂ) * p.2)

namespace Expected

def tensor : Prop :=
  (∀ ψ : SchwartzTests 1, reflectedPV (fun x => ψ !₂[x]) = pv ψ) ∧
  ∀ φ : SchwartzTests 2, Integrable (quotient φ) ∧
    tensorPV φ = (∫ p, quotient φ p) / 4

def identity : Prop := ∀ φ : SchwartzTests 2,
  Tendsto (fun ε => ∫ z, regularized ε z * inverseFourierSchwartz 2 φ z)
    (𝓝[>] 0) (𝓝 (-(Real.pi : ℂ)⁻¹ ^ 2 * tensorPV φ)) ∧
  (∫ z, symbol z * inverseFourierSchwartz 2 φ z) =
    -(Real.pi : ℂ)⁻¹ ^ 2 * tensorPV φ

end Expected
end JointExpansions.AN16.SignProduct
