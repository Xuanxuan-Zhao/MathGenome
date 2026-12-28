import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.LineVariation
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace FourVolumeAnalysis.AN17

variable {X : Type*} [MeasurableSpace X] {m d : ℕ}

/-- For a finite minimizer only comparisons with integrable competitors are needed. -/
def FiniteMinimum (μ : Measure X) (F : Integrand X m d)
    (K : Set (X → State m)) (G : (X → State m) → X → Gradient m d)
    (u : X → State m) : Prop :=
  u ∈ K ∧ Integrable (fun x => F x (u x) (G u x)) μ ∧
  ∀ v ∈ K, Integrable (fun x => F x (v x) (G v x)) μ →
    (∫ x, F x (u x) (G u x) ∂μ) ≤ ∫ x, F x (v x) (G v x) ∂μ

/-- B represents the gradient of the direction. The exceptional set for
gradient linearity may depend on t, while the derivative bound is simultaneous. -/
def DominatedDirection (μ : Measure X) (F : Integrand X m d)
    (K : Set (X → State m)) (G : (X → State m) → X → Gradient m d)
    (u φ : X → State m) (B : X → Gradient m d) : Prop :=
  ∃ (r : ℝ) (M : X → ℝ), 0 < r ∧ Integrable M μ ∧
    (∀ t ∈ Ioo (-r) r, (u + t • φ) ∈ K ∧
      G (u + t • φ) =ᵐ[μ] fun x => G u x + t • B x) ∧
    ∀ᵐ x ∂μ, ∀ t ∈ Ioo (-r) r,
      |deriv (fun s : ℝ => F x (u x + s • φ x) (G u x + s • B x)) t| ≤ M x

def energyDifferential (F : Integrand X m d) (u : X → State m)
    (A : X → Gradient m d) (x : X) :=
  fderiv ℝ (fun z : State m × Gradient m d => F x z.1 z.2) (u x, A x)

def testJacobian (φ : State d → State m) (x : State d) : Gradient m d :=
  WithLp.toLp 2 fun ij => fderiv ℝ φ x (EuclideanSpace.single ij.2 1) ij.1

namespace FirstVariationSpecs

def dominatedFirstVariation : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X} {m d : ℕ}
    {F : Integrand X m d} {K : Set (X → State m)}
    {G : (X → State m) → X → Gradient m d} {u φ : X → State m} {B : X → Gradient m d},
    (∀ s C, AEMeasurable (fun x => F x s C) μ) →
    (∀ᵐ x ∂μ, ContDiff ℝ 1 (fun z : State m × Gradient m d => F x z.1 z.2)) →
    FiniteMinimum μ F K G u → AEMeasurable u μ → AEMeasurable (G u) μ →
    AEMeasurable φ μ → AEMeasurable B μ → DominatedDirection μ F K G u φ B →
    let D := energyDifferential F u (G u)
    (∫ x, D x (φ x, 0) + D x (0, B x) ∂μ) = 0

def distributionalEulerLagrange : Prop :=
  ∀ {m d : ℕ} {Ω : Set (State d)} {F : Integrand (State d) m d}
    {K : Set (State d → State m)} {G : (State d → State m) → State d → Gradient m d}
    {u : State d → State m},
    IsOpen Ω →
    let μ := volume.restrict Ω
    let D := energyDifferential F u (G u)
    let S := fun i x => D x (EuclideanSpace.single i 1, 0)
    let A := fun i j x => D x (0, EuclideanSpace.single (i,j) 1)
    (∀ s C, AEMeasurable (fun x => F x s C) μ) →
    (∀ᵐ x ∂μ, ContDiff ℝ 1 (fun z : State m × Gradient m d => F x z.1 z.2)) →
    FiniteMinimum μ F K G u → AEMeasurable u μ → AEMeasurable (G u) μ →
    (∀ i, LocallyIntegrableOn (S i) Ω) → (∀ i j, LocallyIntegrableOn (A i j) Ω) →
    (∀ φ : State d → State m, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      DominatedDirection μ F K G u φ (testJacobian φ)) →
    ∀ φ : State d → State m, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, (∑ i, S i x * φ x i) +
        (∑ i, ∑ j, A i j x * fderiv ℝ φ x (EuclideanSpace.single j 1) i) ∂μ) = 0

end FirstVariationSpecs
end FourVolumeAnalysis.AN17
