import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.PolarVolume
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.KernelLimit
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CompactTransform

noncomputable section
open JointExpansions.AN19 MeasureTheory Filter Topology
open P102.Specs.U3.TemperedFourier
open scoped ContDiff
namespace JointExpansions.AN16.HomogeneousMultiplier
variable {n : ℕ}

/-- Only values on the sphere enter. Smoothness is expressed using radial projection. -/
def angular (b : E n → ℂ) (ξ : E n) := b (‖ξ‖⁻¹ • ξ)
def SmoothAngular (b : E n → ℂ) := ContDiffOn ℝ ∞ (angular b) {ξ | ξ ≠ 0}
def mult (m : ℝ) (b : E n → ℂ) (ξ : E n) : ℂ := (‖ξ‖ ^ m : ℝ) • angular b ξ
def Cut (χ : E n → ℂ) := ContDiff ℝ ∞ χ ∧ (∀ᶠ ξ in 𝓝 0, χ ξ = 0) ∧
  ∀ ξ, 2 ≤ ‖ξ‖ → χ ξ = 1
def liftSym (a : E n → ℂ) : Sym n := fun z => a z.2

/-- Convolution in the difference variable z, tested against φ(z+y). -/
def Acts (a : E n → ℂ) (K : Tempered n) : Prop :=
  Induces (fourierDual K) a ∧
  (∀ f : SchwartzTests n, ∃ v : Tempered n,
    Induces (fourierDual v) (a * fourier f) ∧
    ∀ φ : SchwartzTests n, ∃ g : SchwartzTests n,
      (∀ z, g z = ∫ y, f y * φ (z + y)) ∧ v φ = K g) ∧
  ∀ (u : DistributionSpace (n := n) ⊤) (h : IsCompact (relativeSupport u)),
    ∃ v : Tempered n, Induces (fourierDual v) (a * compactFourier u h) ∧
    ∀ φ : SchwartzTests n, ∃ g : SchwartzTests n,
      (∀ z, ∃ ψ : SchwartzTests n, (∀ y, ψ y = φ (z + y)) ∧
        g z = JointAnalysis.AN11.compactExtension u h (P102.U4.schwartzToSmooth n ℂ ψ)) ∧
      v φ = K g

namespace Expected
def growth : Prop := ∀ {n : ℕ} [NeZero n] {m : ℝ} {b : E n → ℂ},
  -(n : ℝ) < m → SmoothAngular b →
  LocallyIntegrable (mult m b) volume ∧
  ∃ (k : ℕ) (C : ℝ), ∀ ξ, 1 ≤ ‖ξ‖ → ‖mult m b ξ‖ ≤ C * ‖ξ‖ ^ k

def high : Prop := ∀ {n : ℕ} [NeZero n] {m : ℝ} {b χ : E n → ℂ},
  SmoothAngular b → Cut χ →
  PrincipalHomogeneous Set.univ m (liftSym (χ * mult m b)) (liftSym (mult m b))

def kernels : Prop := ∀ {n : ℕ} [NeZero n] {m : ℝ} {b χ : E n → ℂ},
  -(n : ℝ) < m → SmoothAngular b → Cut χ →
  let a := mult m b
  let l := (1 - χ) * a
  Integrable l ∧ ContDiff ℝ ∞ (inverseFourier l) ∧
  (∀ j : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j (inverseFourier l) x‖ ≤ C) ∧
  ∃ H L : Tempered n, Induces L (inverseFourier l) ∧
    Acts (χ * a) H ∧ Acts l L ∧ Acts a (H + L)
end Expected
end JointExpansions.AN16.HomogeneousMultiplier
