import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

noncomputable section
open scoped ContDiff Real
open Filter Topology
namespace FourVolumes.EQ01.LewyMean

abbrev E := Spatial.Spec.Space 3
def e (i : Fin 3) : E := EuclideanSpace.single i 1
def xyz (x y z : ℝ) : E := x • e 0 + y • e 1 + z • e 2

def L (u : E → ℂ) (q : E) : ℂ :=
  let du := fderiv ℝ u q
  (-(du (e 0))) - Complex.I * du (e 1) +
    2 * Complex.I * (q 0 + Complex.I * q 1) * du (e 2)

def phase (t : ℝ) : ℂ := Real.cos t + Complex.I * Real.sin t

/-- The parameters here are height and radius. -/
def circle (p : ℝ × ℝ) (t : ℝ) : E :=
  xyz (p.2 * Real.cos t) (p.2 * Real.sin t) p.1

def B (u : E → ℂ) (p : ℝ × ℝ) : ℂ :=
  let r := Real.sqrt p.2
  ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
    (r : ℂ) * phase t * u (circle (p.1, r) t)

def Spec.meanType : Prop :=
  ∀ (ψ : ℝ → ℝ) (z₀ : ℝ) (u : E → ℂ),
    ContDiffAt ℝ ∞ ψ z₀ →
    ContDiffAt ℝ 1 u (xyz 0 0 z₀) →
    (∀ᶠ q in 𝓝 (xyz 0 0 z₀), L u q = Complex.ofReal (deriv ψ (q 2))) →
    (∀ z : ℝ, B u (z, 0) = 0) ∧
    ∀ᶠ p in 𝓝 (z₀, (0 : ℝ)), ContinuousAt (B u) p ∧
      (0 < p.2 → DifferentiableAt ℝ (B u) p ∧
        fderiv ℝ (B u) p (0, 1) - Complex.I * fderiv ℝ (B u) p (1, 0) =
          -Complex.ofReal (deriv ψ p.1) / 2)

end FourVolumes.EQ01.LewyMean
