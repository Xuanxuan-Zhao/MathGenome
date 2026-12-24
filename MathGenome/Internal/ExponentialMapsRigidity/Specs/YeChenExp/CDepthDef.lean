import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Limits
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.DiscreteSubset

noncomputable section

open Filter Set
open scoped ENNReal Topology YeChenExp

namespace Specs.YeChenExp.CDepthDef

abbrev depth_type := Set ℂ → (ℂ → ℂ) → ℝ → ℂ → ℝ≥0∞

/-- Depth is extended by zero outside the disk and is infinite at the pole. -/
def depth : depth_type := by
  classical
  exact fun D φ H y =>
    if y ∈ D then
      if φ y = 0 then ∞ else ENNReal.ofReal (-(H / (2 * Real.pi)) * Real.log ‖φ y‖)
    else 0

abbrev DepthDiskFamily_type :=
  Filter ℕ → (ℕ → Set ℂ) → (ℕ → ℂ → ℂ) → (ℕ → ℂ → ℂ) → (ℕ → ℝ) → Prop

/-- A sequence of conformal disk coordinates and positive diverging circumferences. -/
def DepthDiskFamily : DepthDiskFamily_type := fun l D φ inv H =>
  (∀ n, D12Complex.BiholomorphicPair (D n) 𝔻 (φ n) (inv n)) ∧
    (∀ n, 0 < H n) ∧ Tendsto H l atTop

abbrev depthRadius_type := (ℂ → ℂ) → ℂ → ℝ

def depthRadius : depthRadius_type := fun φ z => ‖φ z‖

abbrev depthAngle_type := (ℂ → ℂ) → ℂ → ℝ

/-- The polar angle at the marked point, taken to be zero when its image is zero. -/
def depthAngle : depthAngle_type := fun φ z => Complex.arg (φ z)

abbrev depthDiskNormalization_type := (ℂ → ℂ) → ℂ → ℂ → ℂ

/-- The signed disk automorphism in the coordinate of the original disk. -/
def depthDiskNormalization : depthDiskNormalization_type := fun φ z u =>
  let ρ : ℂ := (depthRadius φ z : ℂ)
  Complex.exp ((depthAngle φ z : ℂ) * Complex.I) * ((ρ - u) / (1 - ρ * u))

abbrev depthNormalizedChart_type := (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ → ℂ

/-- The Riemann map from the unit disk centered at the marked point. -/
def depthNormalizedChart : depthNormalizedChart_type := fun φ inv z u =>
  inv (depthDiskNormalization φ z u)

abbrev markedDepth_type := (ℕ → Set ℂ) → (ℕ → ℂ → ℂ) → (ℕ → ℝ) → (ℕ → ℂ) → ℕ → ℝ≥0∞

def markedDepth : markedDepth_type := fun D φ H z n => depth (D n) (φ n) (H n) (z n)

abbrev depthDelta_type := (ℂ → ℂ) → ℂ → ℝ

/-- The radial logarithm used when the marked radius is in (0, 1). -/
def depthDelta : depthDelta_type := fun φ z => -Real.log (depthRadius φ z)

abbrev depthLogChart_type := (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ → ℂ

/-- The logarithmic parametrization on the right half-plane for a nonzero marked radius. -/
def depthLogChart : depthLogChart_type := fun φ inv z V =>
  inv (Complex.exp ((depthAngle φ z : ℂ) * Complex.I - (depthDelta φ z : ℂ) * V))

abbrev depthHalfPlane_type := Set ℂ

def depthHalfPlane : depthHalfPlane_type := {V | 0 < V.re}

abbrev depthCayley_type := ℂ → ℂ

def depthCayley : depthCayley_type := fun V => (V - 1) / (V + 1)

abbrev DepthReturnParameters_type :=
  Filter ℕ → (ℂ → ℂ) → ℤ → (ℕ → ℕ) → (ℕ → ℝ) → Prop

/-- The entire map, orientation, positive return time and positive limiting length. -/
def DepthReturnParameters : DepthReturnParameters_type := fun l f σ u length =>
  Differentiable ℂ f ∧ (σ = 1 ∨ σ = -1) ∧
    (∀ᶠ n in l, 0 < u n ∧ 0 < length n) ∧
    ∃ limit : ℝ, 0 < limit ∧ Tendsto length l (𝓝 limit)

abbrev DepthRotationAt_type :=
  Filter ℕ → (ℕ → Set ℂ) → (ℕ → ℂ → ℂ) → (ℕ → ℝ) →
    (ℂ → ℂ) → ℤ → (ℕ → ℕ) → (ℕ → ℝ) → ℝ → Prop

/-- The uniform return estimate at a fixed cutoff, with signed length β. -/
def DepthRotationAt : DepthRotationAt_type := fun l D φ H f σ u β b₀ =>
  (∀ᶠ n in l, ∀ y, ENNReal.ofReal b₀ ≤ depth (D n) (φ n) (H n) y →
    (f^[u n]) y ∈ D n) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ y,
    ENNReal.ofReal b₀ ≤ depth (D n) (φ n) (H n) y →
      H n * ‖φ n ((f^[u n]) y) -
        Complex.exp (((-(2 * Real.pi) * (σ : ℝ) * β n / H n : ℝ) : ℂ) *
          Complex.I) * φ n y‖ ≤ ε

abbrev DepthRotations_type :=
  Filter ℕ → (ℕ → Set ℂ) → (ℕ → ℂ → ℂ) → (ℕ → ℝ) →
    (ℂ → ℂ) → ℤ → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℝ) → (ℕ → ℝ) → Prop

/-- The two-return hypothesis with signed lengths a and -b. -/
def DepthRotations : DepthRotations_type := fun l D φ H f σ p q a b =>
  DepthReturnParameters l f σ p a ∧ DepthReturnParameters l f σ q b ∧
    ∀ b₀ : ℝ, 0 < b₀ →
      DepthRotationAt l D φ H f σ p a b₀ ∧
        DepthRotationAt l D φ H f σ q (fun n => -b n) b₀

abbrev DepthAngularField_type := (ℂ → ℂ) → Prop

/-- A continuous unit field away from discrete singularities of the prescribed angular form. -/
def DepthAngularField : DepthAngularField_type := fun ν =>
  ∃ S : Set ℂ, S ⊆ 𝔻 ∧ IsDiscrete S ∧
    (∀ s ∈ 𝔻 \ S, ContinuousWithinAt ν 𝔻 s ∧ ‖ν s‖ = 1) ∧
    ∀ s ∈ S, ∃ ω : ℂ, ‖ω‖ = 1 ∧
      Tendsto (fun ζ : ℂ => ν (s + ζ) - ω * (ζ / (‖ζ‖ : ℂ))) (𝓝[≠] 0) (𝓝 0)

abbrev DepthFieldLimit_type := Filter ℕ → (ℕ → ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ) → Prop

def DepthFieldLimit : DepthFieldLimit_type := fun l ψ μ ν =>
  Field.LocallyL1ConvergesOn l (fun _ => 𝔻) 𝔻 (fun n => Field.pullback (ψ n) μ) ν ∧
    DepthAngularField ν

def depth_polar_type : Prop :=
  ∀ (φ : ℂ → ℂ) (z : ℂ),
    φ z = (depthRadius φ z : ℂ) * Complex.exp ((depthAngle φ z : ℂ) * Complex.I) ∧
    (depthRadius φ z = 0 → depthAngle φ z = 0)

def depth_normalizedChart_spec_type : Prop :=
  ∀ {D : Set ℂ} {φ inv : ℂ → ℂ} {z : ℂ},
    D12Complex.BiholomorphicPair D 𝔻 φ inv → z ∈ D →
    let ψ := depthNormalizedChart φ inv z
    (∃ ψInv, D12Complex.BiholomorphicPair 𝔻 D ψ ψInv) ∧
      ψ 0 = z ∧ ∀ u ∈ 𝔻, φ (ψ u) = depthDiskNormalization φ z u

def depth_logChart_spec_type : Prop :=
  ∀ {D : Set ℂ} {φ inv : ℂ → ℂ} {z : ℂ},
    D12Complex.BiholomorphicPair D 𝔻 φ inv → z ∈ D → 0 < depthRadius φ z →
    MapsTo (depthLogChart φ inv z) depthHalfPlane D ∧ depthLogChart φ inv z 1 = z

def depth_cayley_spec_type : Prop :=
  D12Complex.BiholomorphicPair depthHalfPlane 𝔻 depthCayley (fun u => (1 + u) / (1 - u))

end Specs.YeChenExp.CDepthDef
