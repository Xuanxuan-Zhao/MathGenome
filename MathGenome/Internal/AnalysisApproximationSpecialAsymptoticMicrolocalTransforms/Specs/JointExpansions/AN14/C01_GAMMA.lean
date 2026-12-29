import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.GammaMoments
import Mathlib.Analysis.Meromorphic.Complex

open Filter MeasureTheory Set
open scoped Topology
namespace JointExpansions.AN14.Specs

def Gamma_halfPlane : Prop :=
  ∀ z : ℂ, 0 < z.re →
    Complex.Gamma z = Complex.GammaIntegral z ∧ AnalyticAt ℂ Complex.Gamma z ∧
    ∀ k : ℕ, IntegrableOn (gammaMoment k z) (Ioi 0) ∧
      iteratedDeriv k Complex.Gamma z = ∫ t in Ioi (0 : ℝ), gammaMoment k z t

def Gamma_normalization : Prop :=
  Complex.Gamma 1 = 1 ∧ (∀ x : ℝ, Complex.Gamma x = (Real.Gamma x : ℂ)) ∧
  (∀ z : ℂ, z ≠ 0 → Complex.Gamma (z + 1) = z * Complex.Gamma z) ∧
  ∀ a : ℂ, ∀ᶠ z in 𝓝[≠] a, Complex.Gamma (z + 1) = z * Complex.Gamma z

def Gamma_continuation : Prop :=
  Meromorphic Complex.Gamma ∧
  ∀ z : ℂ, (∀ n : ℕ, z ≠ -(n : ℂ)) → AnalyticAt ℂ Complex.Gamma z

def Gamma_simplePole : Prop :=
  ∀ n : ℕ, meromorphicOrderAt Complex.Gamma (-(n : ℂ)) = -1 ∧
    Tendsto (fun z : ℂ => (z + n) * Complex.Gamma z) (𝓝[≠] (-(n : ℂ)))
      (𝓝 ((-1 : ℂ) ^ n / n.factorial))

end JointExpansions.AN14.Specs
