import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.GaussSeries

open Filter Topology Set
namespace JointExpansions.AN14

abbrev GaussParam := ℂ × ℂ × ℂ

def GaussContinuation (D : ℂ → Prop) (f : ℂ → ℂ → ℂ → ℂ → ℂ)
    (F : GaussParam × ℂ → ℂ) : Prop :=
  (∀ p : GaussParam, D p.2.2 → ∀ z ∈ gaussDomain, DifferentiableAt ℂ F (p,z)) ∧
  ∀ p : GaussParam, D p.2.2 →
    (∀ z : ℂ, ‖z‖ < 1 → F (p,z) = f p.1 p.2.1 p.2.2 z) ∧
    ∀ g : ℂ → ℂ, DifferentiableOn ℂ g gaussDomain →
      g =ᶠ[𝓝 0] f p.1 p.2.1 p.2.2 → EqOn g (fun z => F (p,z)) gaussDomain

namespace Specs

def regGauss_slit : Prop := ∃ F, GaussContinuation (fun _ => True) regularizedGaussSeries F

def gauss_slit : Prop := ∃ F, GaussContinuation allowed gaussSeries F

end Specs
end JointExpansions.AN14
