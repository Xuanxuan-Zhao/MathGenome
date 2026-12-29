import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace A056.OT.Radial

/-- Borel representatives of the profiles, with essential bounds on the open interval. -/
def Bounds (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  Measurable f ∧ ∃ m M : ℝ, 0 < m ∧
    ∀ᵐ r ∂(volume.restrict (Ioo a b)), m ≤ f r ∧ f r ≤ M

def density (f : ℝ → ℝ) (a b : ℝ) : ℝ → ℝ≥0∞ :=
  (Ioo a b).indicator fun r => ENNReal.ofReal (f r)

/-- For the ball we may omit its center, a Lebesgue null set. -/
def law (n : ℕ) (f : ℝ → ℝ) (a b : ℝ) : Measure (E n) :=
  volume.withDensity fun x => density f a b ‖x‖

/-- The unnormalized radial measure has density r^(n-1) f(r) on (a,b). -/
def radii (n : ℕ) (f : ℝ → ℝ) (a b : ℝ) : Measure ℝ :=
  volume.withDensity fun r => ENNReal.ofReal (r ^ (n - 1)) * density f a b r

def transport {n : ℕ} (θ : ℝ → ℝ) (x : E n) : E n :=
  θ ‖x‖ • (‖x‖⁻¹ • x)

def Matches (n : ℕ) (f g : ℝ → ℝ) (a b R : ℝ) (θ : ℝ → ℝ) : Prop :=
  MapsTo θ (Icc a b) (Icc 0 R) ∧ ∀ r ∈ Icc a b,
    radii n g 0 R (Iic (θ r)) = radii n f a b (Iic r)

def statement : Prop :=
  ∀ {n : ℕ} {a b R : ℝ} {f g : ℝ → ℝ}, 2 ≤ n → 0 < a → a < b → 0 < R →
    Bounds f a b → Bounds g 0 R →
    IsProbabilityMeasure (law n f a b) → IsProbabilityMeasure (law n g 0 R) →
    ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMonoOn θ (Icc a b) ∧
      (∀ r ≤ a, θ r = 0) ∧ (∀ r ≥ b, θ r = R) ∧ Matches n f g a b R θ ∧
      (∀ ψ, Matches n f g a b R ψ → EqOn ψ θ (Icc a b)) ∧
      MeasurePreserving (transport θ) (law n f a b) (law n g 0 R)

end A056.OT.Radial
