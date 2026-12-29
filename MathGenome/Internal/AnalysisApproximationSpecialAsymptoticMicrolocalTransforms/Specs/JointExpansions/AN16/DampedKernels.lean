import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.LebesgueValues

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace JointExpansions.AN16

def abelKernel (ε v : ℝ) := ε / (Real.pi * (ε^2 + v^2))
def gaussianKernel (ε v : ℝ) :=
  Real.exp (-v^2 / (4 * ε)) / Real.sqrt (4 * Real.pi * ε)

def KernelProperties (K : ℝ → ℝ → ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε →
    (∀ v, 0 ≤ K ε v) ∧ Integrable (K ε) ∧ (∫ v, K ε v) = 1 ∧
    (∀ v, K ε (-v) = K ε v) ∧ AntitoneOn (K ε) (Ici 0)) ∧
  ∀ δ : ℝ, 0 < δ →
    Tendsto (fun ε => ∫ v in {v : ℝ | δ ≤ |v|}, K ε v) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε => K ε δ) (𝓝[>] 0) (𝓝 0)

def DampedFormula (m K : ℝ → ℝ → ℝ) (J : Expected.dampedInverseType) : Prop :=
  ∀ (g : ℝ → ℂ) (hg : Integrable g) (ε : ℝ), 0 < ε → ∀ u : ℝ,
    Integrable (fun ξ : ℝ => Complex.exp (Complex.I * ↑(u * ξ)) *
      (m ε ξ : ℂ) * lineFourier g ξ) ∧
    Integrable (fun v : ℝ => (K ε v : ℂ) * g (u - v)) ∧
    J g hg ε u = ∫ v : ℝ, (K ε v : ℂ) * g (u - v)

namespace Expected
def abelDamping : Prop := KernelProperties abelKernel ∧
  DampedFormula (fun ε ξ => Real.exp (-ε * |ξ|)) abelKernel abelInverse
def gaussianDamping : Prop := KernelProperties gaussianKernel ∧
  DampedFormula (fun ε ξ => Real.exp (-ε * ξ^2)) gaussianKernel gaussianInverse
end Expected
end JointExpansions.AN16
