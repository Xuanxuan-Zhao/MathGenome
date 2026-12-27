import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Gaussian

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace JointAnalysis.AN08
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

def coordD (i : Fin n) (h : E n → ℝ) (x : E n) :=
  fderiv ℝ h x (EuclideanSpace.single i 1)

def normalDensity (x : E n) :=
  (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)

/-- Parametrize lines by a Lebesgue-a.e. base point, allowing translations
of the real parameter along the same line. -/
def normalBoundary (i : Fin n) (h : E n → ℝ) : Prop :=
  ∀ᵐ x : E n ∂volume,
    let f := fun t : ℝ => (fun y => normalDensity y * h y)
      (x + t • EuclideanSpace.single i (1 : ℝ))
    Tendsto f atBot (𝓝 0) ∧ Tendsto f atTop (𝓝 0)

def normalConditions (i : Fin n) (h : E n → ℝ) : Prop :=
  Integrable (fun x => x i * h x) (stdGaussian (E n)) ∧
  Integrable (coordD i h) (stdGaussian (E n)) ∧ normalBoundary i h

def generatorConditions (v h : E n → ℝ) : Prop :=
  ∀ i : Fin n, normalConditions i (fun x => v x * coordD i h x) ∧
    Integrable (fun x => v x * coordD i (coordD i h) x) (stdGaussian (E n)) ∧
    Integrable (fun x => coordD i v x * coordD i h x) (stdGaussian (E n))

def expGrowth (h : E n → ℝ) : Prop :=
  ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧ ∀ x, |h x| ≤ C * Real.exp (a * ‖x‖)

def expGrowthOne (h : E n → ℝ) : Prop :=
  expGrowth h ∧ ∀ i, expGrowth (coordD i h)

namespace Specs
def byParts : Prop :=
  ∀ {n : ℕ} (i : Fin n) (h : E n → ℝ), ContDiff ℝ 1 h → normalConditions i h →
    (∫ x : E n, x i * h x ∂stdGaussian (E n)) =
      ∫ x, coordD i h x ∂stdGaussian (E n)

def generator : Prop :=
  ∀ {n : ℕ} (v h : E n → ℝ), ContDiff ℝ 1 v → ContDiff ℝ 2 h →
    generatorConditions v h →
    (∫ x : E n, v x * ((∑ i, coordD i (coordD i h) x) -
      ∑ i, x i * coordD i h x) ∂stdGaussian (E n)) =
    -(∫ x, ∑ i, coordD i v x * coordD i h x ∂stdGaussian (E n))

def growthZero : Prop :=
  ∀ {n : ℕ} (h : E n → ℝ), Continuous h → expGrowth h →
    Integrable h (stdGaussian (E n)) ∧ ∀ i, normalBoundary i h

def growthOne : Prop :=
  ∀ {n : ℕ} (h : E n → ℝ), ContDiff ℝ 1 h → expGrowthOne h →
    ∀ i, normalConditions i h

def growthTwo : Prop :=
  ∀ {n : ℕ} (v h : E n → ℝ), ContDiff ℝ 1 v → ContDiff ℝ 2 h →
    expGrowthOne v → expGrowthOne h → (∀ i j, expGrowth (coordD i (coordD j h))) →
    generatorConditions v h

def boundedGrowth : Prop :=
  ∀ {n : ℕ} (h : E n → ℝ) (C : ℝ), ContDiff ℝ 1 h → 0 ≤ C →
    (∀ x, ‖fderiv ℝ h x‖ ≤ C) →
    (∀ x, |h x| ≤ |h 0| + C * ‖x‖) ∧ expGrowthOne h

def boundedSecond : Prop :=
  ∀ {n : ℕ} (h : E n → ℝ) (C : ℝ), ContDiff ℝ 2 h → 0 ≤ C →
    (∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ C) →
    ∀ i j, expGrowth (coordD i (coordD j h))

end Specs
end JointAnalysis.AN08
