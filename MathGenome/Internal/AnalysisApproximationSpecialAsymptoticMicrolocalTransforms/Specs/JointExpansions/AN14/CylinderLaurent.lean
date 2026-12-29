import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C03_BESSEL_FIRST
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.BesselSeries

open Complex
open scoped Topology
namespace JointExpansions.AN14.Specs

def cylinder_entire : Prop :=
  ∀ (m : ℤ) (z : ℂ), AnalyticAt ℂ (besselJ m) z ∧ AnalyticAt ℂ (besselI m) z

def cylinder_symmetry : Prop :=
  ∀ (n : ℕ) (z : ℂ), besselJ (-↑n) z = (-1)^n * besselJ n z ∧
    besselI (-↑n) z = besselI n z

def cylinder_integer_series : Prop :=
  ∀ (n : ℕ) (z : ℂ), besselJ n z = AN15.besselJ n z ∧
    HasSum (fun k : ℕ => (z/2)^(n+2*k) / (k.factorial * ((n+k).factorial : ℂ)))
      (besselI n z)

def cylinder_laurent : Prop :=
  ∀ (z t : ℂ), t ≠ 0 →
    HasSum (fun m : ℤ => besselJ m z * t^m) (exp (z/2 * (t - t⁻¹))) ∧
    HasSum (fun m : ℤ => besselI m z * t^m) (exp (z/2 * (t + t⁻¹)))

def cylinder_laurent_normal : Prop :=
  ∀ p : ℂ × ℂ, p.2 ≠ 0 → ∃ M : ℤ → ℝ, Summable M ∧
    ∀ᶠ q in 𝓝 p, ∀ m : ℤ,
      ‖besselJ m q.1 * q.2^m‖ ≤ M m ∧ ‖besselI m q.1 * q.2^m‖ ≤ M m

end JointExpansions.AN14.Specs
