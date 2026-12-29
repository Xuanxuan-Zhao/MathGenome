import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch04.HomotopyIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open D12Complex Set Filter Topology
open scoped unitInterval
noncomputable section
namespace JointExpansions.AN15

def saddleAmplitude (a Z : ℂ → ℂ) (w : ℂ) := a (Z w) * deriv Z w

/-- Use the real coordinate itself as parameter on the middle arc.
The inverse chart is described by its phase identity and inverse germ with chosen square root. -/
def SteepestSpec : Prop :=
  ∀ (U : Set ℂ) (a Φ : ℂ → ℂ) (z : ℂ) (B Z : ℂ → ℂ)
    (γ η : PiecewiseC1Path) (r c : ℝ),
    HolomorphicOn U a → HolomorphicOn U Φ → z ∈ U →
    deriv Φ z = 0 → deriv (deriv Φ) z ≠ 0 → (B z)^2 = deriv (deriv Φ) z →
    AnalyticAt ℂ B z → Z 0 = z → (∀ᶠ w in 𝓝 (0 : ℂ), (Z w - z) * B (Z w) = w) →
    0 < r → 0 < c → η.path.a ≤ -r → r ≤ η.path.b →
    (∀ t : ℝ, t ∈ Icc (-r) r → AnalyticAt ℂ Z (t : ℂ) ∧ η t = Z t ∧
      Φ (Z t) - Φ z = (t : ℂ)^2 / 2) →
    (∀ t ∈ Icc η.path.a η.path.b, r < |t| → c ≤ (Φ (η t) - Φ z).re) →
    γ.trace ⊆ U → η.trace ⊆ U →
    ∀ H : C(I × I, ℂ), (∀ p, H p ∈ U) →
    (∀ t : I, H (0,t) = γ (γ.path.a + (γ.path.b - γ.path.a) * (t : ℝ))) →
    (∀ t : I, H (1,t) = η (η.path.a + (η.path.b - η.path.a) * (t : ℝ))) →
    (∀ u : I, H (u,0) = γ.path.source) → (∀ u : I, H (u,1) = γ.path.target) →
    saddleAmplitude a Z 0 = a z / B z ∧
    (∀ L : ℝ, let f := fun t : ℝ => Complex.exp (-(L : ℂ) * Φ (Z t)) * saddleAmplitude a Z t;
              (∫ t in -r..r, Complex.exp (-(L : ℂ) * Φ (η t)) * a (η t) * deriv η.path.toFun t) =
                (∫ t in -r..r, f t) ∧
              (∫ t in r..-r, f t) = -(∫ t in -r..r, f t)) ∧
    ∀ N : ℕ, 1 ≤ N → ∃ C : ℝ, ∀ᶠ L : ℝ in atTop, ∃ R : ℂ, ‖R‖ ≤ C / L^N ∧
      γ.integral (fun x => Complex.exp (-(L : ℂ) * Φ x) * a x) =
        Complex.exp (-(L : ℂ) * Φ z) * (Real.sqrt (2 * Real.pi / L) : ℂ) *
          ((∑ j ∈ Finset.range N, iteratedDeriv (2*j) (saddleAmplitude a Z) 0 /
            (2^j * (j.factorial : ℂ) * (L : ℂ)^j)) + R)
end JointExpansions.AN15
