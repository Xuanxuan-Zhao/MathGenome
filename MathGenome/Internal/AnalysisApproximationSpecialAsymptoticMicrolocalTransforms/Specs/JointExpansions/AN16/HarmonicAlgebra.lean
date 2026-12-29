import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.HarmonicData

noncomputable section
open MvPolynomial
namespace JointExpansions.AN16

def radiusSq : Poly3 := ∑ i : Fin 3, (MvPolynomial.X i)^2

namespace Expected

def restrictionInjective : Prop :=
  ∀ l : ℕ, Set.InjOn sphereRestriction (homogeneousSubmodule (Fin 3) ℂ l : Set Poly3)

def laplacianRadial : Prop :=
  ∀ a b : ℕ, 1 ≤ a → ∀ H ∈ harmonicPolys b,
    polyLaplacian (radiusSq ^ a * H) =
      ((2 * (a : ℂ)) * (2 * b + 2 * a + 1)) • (radiusSq ^ (a-1) * H)

def harmonicDecomposition : Prop :=
  ∀ l : ℕ, ∀ p : Poly3, p.IsHomogeneous l →
    ∃! H : ℕ → Poly3, (∀ a, H a ∈ harmonicPolys (l - 2*a)) ∧
      (∀ a, l / 2 < a → H a = 0) ∧
      p = ∑ a ∈ Finset.range (l / 2 + 1), radiusSq ^ a * H a

def harmonicDimension : Prop :=
  ∀ l : ℕ, Module.finrank ℂ (sphericalHarmonics l) = 2*l+1

def restrictionSpan : Prop :=
  LinearMap.range sphereRestriction = ⨆ l : ℕ, sphericalHarmonics l

end Expected
end JointExpansions.AN16
