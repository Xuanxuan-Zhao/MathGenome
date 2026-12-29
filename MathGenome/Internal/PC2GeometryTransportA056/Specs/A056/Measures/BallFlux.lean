import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PerimeterData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace
namespace A056.BallFlux
variable {n : ℕ}

def radii (Ω : Set (E n)) (x : E n) : Set ℝ :=
  {r | 0 < r ∧ closedBall x r ⊆ Ω}

def mass (s : Set (E n)) (x : E n) (r : ℝ) : ℝ :=
  (euclideanVolume n).real (s ∩ ball x r)

def area (s : Set (E n)) (x : E n) (r : ℝ) : ℝ≥0∞ :=
  H (↑(n-1) : ℝ) (s ∩ sphere x r)

def flux (s : Set (E n)) {Ω : Set (E n)} (μ : Measure Ω) (ν : Ω → E n)
    (x : E n) (r : ℝ) (X : E n → E n) : Prop :=
  (∫ y in Subtype.val ⁻¹' ball x r, ⟪X y.val, ν y⟫ ∂μ) =
    (∫ y in s ∩ ball x r, divergence X y ∂euclideanVolume n) -
    ∫ y in s ∩ sphere x r, ⟪X y, r⁻¹ • (y - x)⟫ ∂H (↑(n-1) : ℝ)

def statement : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω s : Set (E n)}, IsOpen Ω →
    HasLocallyFinitePerimeter Ω s → ∀ {μ : Measure Ω} {ν : Ω → E n},
    IsOutwardPolar s μ ν → ∀ x ∈ Ω,
    (∀ a b : ℝ, a ≤ b → Icc a b ⊆ radii Ω x →
      AbsolutelyContinuousOnInterval (mass s x) a b ∧
      IntervalIntegrable (fun t => (area s x t).toReal) volume a b ∧
      mass s x b - mass s x a = ∫ t in a..b, (area s x t).toReal) ∧
    ∀ᵐ r : ℝ, r ∈ radii Ω x →
      area s x r < ∞ ∧
      HasDerivAt (mass s x) (area s x r).toReal r ∧
      μ (Subtype.val ⁻¹' sphere x r) = 0 ∧
      perimeter (s ∩ ball x r) univ ≤ μ (Subtype.val ⁻¹' ball x r) + area s x r ∧
      ∀ X, IsBVTest Ω X → flux s μ ν x r X

end A056.BallFlux
