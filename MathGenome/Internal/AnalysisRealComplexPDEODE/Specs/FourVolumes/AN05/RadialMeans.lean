import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C04_SUBMEAN
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Holo
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace FourVolumes.AN05.Radial

variable {n : ℕ}

def ballLaw (n : ℕ) := (lebesgueVolume n).restrict (euclideanBall 0 1)

/-- Solid angle measure, obtained by projecting the uniform unit ball radially.
The origin is null in positive dimension. In dimension zero this gives the point mass. -/
def sphereLaw (n : ℕ) := (ballLaw n).map (fun x => (euclideanLength x)⁻¹ • x)

/-- Unnormalized laws. The scales occur in the evaluation map x ↦ a + r • x.
Taking the constant density 1 gives the ball, and any normalized radial
density supported on the unit ball gives its scaled averages. -/
def IsAveragingLaw (μ : Measure (Cn n)) : Prop :=
  μ = sphereLaw n ∨ μ = ballLaw n ∨
  ∃ k : Cn n → ℝ≥0∞, Measurable k ∧
    (∀ x y, euclideanLength x = euclideanLength y → k x = k y) ∧
    μ = (ballLaw n).withDensity k ∧ IsFiniteMeasure μ

def loss (μ : Measure (Cn n)) (u : Cn n → EReal) (a : Cn n) (M r : ℝ) :=
  ∫⁻ x, ((M : EReal) - u (a + r • x)).toENNReal ∂μ

/-- Deficit form of the mean inequalities, including infinite deficits.
The same mass divides every term, and scale zero evaluates at the centre. -/
def MeanBounds : Prop :=
  ∀ {n : ℕ} {D : Set (Cn n)} {u : Cn n → EReal}, IsPlurisubharmonicOn D u →
    ∀ {a : Cn n} {R : ℝ}, 0 ≤ R → euclideanClosedBall a R ⊆ D →
    (∃ M : ℝ, ∀ z ∈ euclideanClosedBall a R, u z ≤ M) ∧
    ∀ M : ℝ, (∀ z ∈ euclideanClosedBall a R, u z ≤ M) →
    ∀ μ : Measure (Cn n), IsAveragingLaw μ →
    AntitoneOn (loss μ u a M) (Icc 0 R)

def MeanIdentity {n : ℕ} (D : Set (Cn n)) (f : Cn n → ℝ) : Prop :=
  ∀ {a : Cn n} {r : ℝ}, 0 ≤ r → euclideanClosedBall a r ⊆ D →
    ∀ μ : Measure (Cn n), IsAveragingLaw μ →
    Integrable (fun x => f (a + r • x)) μ ∧
    (∫ x, f (a + r • x) ∂μ) = μ.real univ * f a

def BothSigns : Prop :=
  ∀ {n : ℕ} {D : Set (Cn n)} {f : Cn n → ℝ},
    IsPlurisubharmonicOn D (fun x => f x) →
    IsPlurisubharmonicOn D (fun x => ↑(-f x)) → MeanIdentity D f

def HolomorphicMeans : Prop :=
  ∀ {n : ℕ} {D : Set (Cn n)} {f : Cn n → ℂ}, IsOpen D → HolomorphicOn f D →
    MeanIdentity D (fun x => (f x).re) ∧ MeanIdentity D (fun x => (f x).im)

end FourVolumes.AN05.Radial
