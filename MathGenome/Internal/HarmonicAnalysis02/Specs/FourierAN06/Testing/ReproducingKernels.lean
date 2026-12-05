import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open MeasureTheory Set
open scoped SchwartzMap FourierTransform Laplacian Convolution Topology

namespace FourierAN06.Testing.Reproducing

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Kernel (d : ℕ) := 𝓢(Space d, ℂ)
abbrev L2 (d : ℕ) := Lp ℂ 2 (volume : Measure (Space d))

variable {d : ℕ}

def IsReal (H : Kernel d) : Prop := ∀ x, (H x).im = 0

def IsEven (H : Kernel d) : Prop := ∀ x, H (-x) = H x

def IsRadial (H : Kernel d) : Prop := ∀ x y, ‖x‖ = ‖y‖ → H x = H y

def IsRadialBump (b : Kernel d) : Prop :=
  b ≠ 0 ∧ IsReal b ∧ IsRadial b ∧ tsupport b ⊆ Metric.closedBall 0 1

def laplacianPower (k : ℕ) (b : Kernel d) : Kernel d :=
  (fun u : Kernel d => Δ u)^[k] b

def scale (H : Kernel d) (t : ℝ) (x : Space d) : ℂ :=
  ((t ^ d)⁻¹ : ℝ) • H (t⁻¹ • x)

def convolution (H f : Space d → ℂ) : Space d → ℂ :=
  H ⋆[ContinuousLinearMap.mul ℂ ℂ] f

def scaleMeasure : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal t⁻¹)

def rayMass (H : Kernel d) (ξ : Space d) : ℝ :=
  ∫ t, ‖𝓕 H (t • ξ)‖ ^ 2 ∂scaleMeasure

def HasVanishingMoments (H : Kernel d) (m : ℕ) : Prop :=
  ∀ α : Fin d → ℕ, (∑ j, α j) ≤ m →
    ∫ x : Space d, H x * ∏ j, (x j : ℂ) ^ (α j) = 0

structure IsNormalizedKernel (ψ : Kernel d) : Prop where
  real : IsReal ψ
  even : IsEven ψ
  radial : IsRadial ψ
  support : tsupport ψ ⊆ Metric.closedBall 0 1
  meanZero : ∫ x, ψ x = 0
  rayIntegrable : ∀ ξ, Integrable (fun t : ℝ => ‖𝓕 ψ (t • ξ)‖ ^ 2) scaleMeasure
  rayMass_one : ∀ ξ, ξ ≠ 0 → rayMass ψ ξ = 1

structure IsReproducingPair (ψ Φ : Kernel d) : Prop where
  normalized : IsNormalizedKernel ψ
  real : IsReal Φ
  even : IsEven Φ
  compactSupport : HasCompactSupport Φ
  mass_one : ∫ x, Φ x = 1
  fourier_low : ∀ ξ, 𝓕 Φ ξ =
    1 - ((∫ t in Ioc 0 1, ‖𝓕 ψ (t • ξ)‖ ^ 2 ∂scaleMeasure) : ℝ)
  fourier_high : ∀ ξ, ξ ≠ 0 → 𝓕 Φ ξ =
    ((∫ t in Ioi 1, ‖𝓕 ψ (t • ξ)‖ ^ 2 ∂scaleMeasure) : ℝ)
  finite_window : ∀ a b : ℝ, 0 < a → a < b → ∀ x,
    IntegrableOn (fun t => convolution (scale ψ t) (scale ψ t) x) (Ioc a b)
      scaleMeasure ∧
    (∫ t in Ioc a b, convolution (scale ψ t) (scale ψ t) x ∂scaleMeasure) =
      scale Φ a x - scale Φ b x
  delta_identity : ∀ u : Kernel d,
    IntegrableOn (fun t => ∫ x, convolution (scale ψ t) (scale ψ t) x * u x)
      (Ioc 0 1) scaleMeasure ∧
    (∫ x, Φ x * u x) =
      u 0 - ∫ t in Ioc 0 1, (∫ x, convolution (scale ψ t) (scale ψ t) x * u x)
        ∂scaleMeasure

/-- The L² class of the actual convolution. The convolution theorem below
certifies membership for every scale used in the reproducing formula. -/
def convolutionL2 (H : Kernel d) (t : ℝ) (f : L2 d) : L2 d := by
  classical
  exact
    if h : MemLp (convolution (scale H t) f) 2 volume then h.toLp _ else 0

/-- The reproducing formula tested after translating and reflecting the kernels. -/
def TemperedWindowStatement : Prop :=
  ∀ d : ℕ, ∀ {ψ Φ : Kernel d}, IsReproducingPair ψ Φ →
    ∀ a b : ℝ, 0 < a → a < b → ∀ x : Space d, ∀ T : 𝓢'(Space d, ℂ),
      ∃ (S : ℝ → Kernel d) (A B : Kernel d),
        (∀ t ∈ Ioc a b, ∀ y, S t y = convolution (scale ψ t) (scale ψ t) (x - y)) ∧
        (∀ y, A y = scale Φ a (x - y)) ∧
        (∀ y, B y = scale Φ b (x - y)) ∧
        IntegrableOn (fun t => T (S t)) (Ioc a b) scaleMeasure ∧
        (∫ t in Ioc a b, T (S t) ∂scaleMeasure) = T A - T B

def RadialBumpStatement : Prop :=
  ∀ d : ℕ, 0 < d → ∃ b : Kernel d, IsRadialBump b

def NormalizationStatement : Prop :=
  ∀ d : ℕ, 0 < d → ∀ k : ℕ, 0 < k → ∀ b : Kernel d, IsRadialBump b →
    ∃ c : ℝ, 0 < c ∧
      (∀ ξ : Space d, ξ ≠ 0 →
        0 < rayMass (laplacianPower k b) ξ ∧
        c = (Real.sqrt (rayMass (laplacianPower k b) ξ))⁻¹) ∧
      IsNormalizedKernel (c • laplacianPower k b) ∧
      ∀ m : ℕ, m < 2 * k → HasVanishingMoments (c • laplacianPower k b) m

def ReproducingPairStatement : Prop :=
  ∀ d : ℕ, 0 < d → ∀ ψ : Kernel d, IsNormalizedKernel ψ →
    ∃ Φ : Kernel d, IsReproducingPair ψ Φ

def LaplacianPairStatement : Prop :=
  ∀ d : ℕ, 0 < d → ∀ k : ℕ, 0 < k → ∀ b : Kernel d, IsRadialBump b →
    ∃ (c : ℝ) (Φ : Kernel d), 0 < c ∧
      (∀ ξ : Space d, ξ ≠ 0 →
        c = (Real.sqrt (rayMass (laplacianPower k b) ξ))⁻¹) ∧
      IsReproducingPair (c • laplacianPower k b) Φ ∧
      ∀ m : ℕ, m < 2 * k → HasVanishingMoments (c • laplacianPower k b) m

def ReproducingExistenceStatement : Prop :=
  ∀ d : ℕ, 0 < d → ∃ ψ Φ : Kernel d, IsReproducingPair ψ Φ

def L2ConvolutionStatement : Prop :=
  ∀ d : ℕ, ∀ (H : Kernel d) (t : ℝ), 0 < t → ∀ f : L2 d,
    MemLp (convolution (scale H t) f) 2 volume ∧
    ((convolutionL2 H t f : L2 d) : Space d → ℂ) =ᵐ[volume] convolution (scale H t) f

def L2WindowStatement : Prop :=
  ∀ d : ℕ, ∀ {ψ Φ : Kernel d}, IsReproducingPair ψ Φ →
    ∀ a b : ℝ, 0 < a → a < b → ∀ f : L2 d,
      IntegrableOn (fun t => convolutionL2 ψ t (convolutionL2 ψ t f)) (Ioc a b)
        scaleMeasure ∧
      (∫ t in Ioc a b, convolutionL2 ψ t (convolutionL2 ψ t f) ∂scaleMeasure) =
        convolutionL2 Φ a f - convolutionL2 Φ b f

def L2SquareStatement : Prop :=
  ∀ d : ℕ, 0 < d → ∀ ψ : Kernel d, IsNormalizedKernel ψ → ∀ f : L2 d,
    Integrable (fun t => ‖convolutionL2 ψ t f‖ ^ 2) scaleMeasure ∧
    (∫ t, ‖convolutionL2 ψ t f‖ ^ 2 ∂scaleMeasure) = ‖f‖ ^ 2

end FourierAN06.Testing.Reproducing
