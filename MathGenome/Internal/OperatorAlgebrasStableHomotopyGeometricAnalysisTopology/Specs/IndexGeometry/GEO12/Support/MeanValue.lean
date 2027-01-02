import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace
namespace Specs.IndexGeometry.GEO12.MeanValue

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

def Test (c : E d) (φ : E d → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ ball c 1

/-- In normal coordinates ρ is the volume density and A is ρ times
the inverse metric. Allow measurable uniformly elliptic coefficients. -/
def Bounds (c : E d) (B : ℝ) (ρ : E d → ℝ) (A : E d → E d →L[ℝ] E d) : Prop :=
  AEStronglyMeasurable ρ (volume.restrict (ball c 1)) ∧
  AEStronglyMeasurable A (volume.restrict (ball c 1)) ∧
  ∀ᵐ x ∂volume.restrict (ball c 1), B⁻¹ ≤ ρ x ∧ ρ x ≤ B ∧ ‖A x‖ ≤ B ∧
    ∀ ξ, B⁻¹ * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ

/-- Local H¹ with distributional gradient g, and the weak subsolution inequality. -/
def Subsolution (c : E d) (L : ℝ) (ρ : E d → ℝ) (A : E d → E d →L[ℝ] E d)
    (v : E d → ℝ) : Prop :=
  (∀ᵐ x ∂volume.restrict (ball c 1), 0 ≤ v x) ∧
  ∃ g : E d → E d,
    (∀ r : ℝ, r < 1 → MemLp v 2 (volume.restrict (ball c r)) ∧
      MemLp g 2 (volume.restrict (ball c r))) ∧
    ∀ φ, Test c φ →
      (∀ ξ : E d, (∫ x in ball c 1, φ x * ⟪g x, ξ⟫_ℝ) =
        -(∫ x in ball c 1, v x * ⟪gradient φ x, ξ⟫_ℝ)) ∧
      ((∀ x, 0 ≤ φ x) →
        (∫ x in ball c 1, ⟪A x (g x), gradient φ x⟫_ℝ) ≤
          L * ∫ x in ball c 1, ρ x * v x * φ x)

/-- Essential upper bound, also pointwise on continuous representatives. -/
def Upper (c : E d) (r : ℝ) (v : E d → ℝ) (a : ℝ) : Prop :=
  (∀ᵐ x ∂volume.restrict (ball c r), v x ≤ a) ∧
  (ContinuousOn v (ball c r) → ∀ x ∈ ball c r, v x ≤ a)

def l2 : Prop :=
  ∀ d : ℕ, d = 2 ∨ d = 4 → ∀ B : ℝ, 1 ≤ B → ∃ C : ℝ, 0 < C ∧
    ∀ (c : E d) ρ A, Bounds c B ρ A → ∀ L, L ≤ B → ∀ v, Subsolution c L ρ A v →
    ∀ r R : ℝ, 0 < r → r < R → R ≤ 1 →
    IntegrableOn (fun x => ρ x * v x ^ 2) (ball c R) →
    Upper c r v (C / (R-r)^2 * Real.sqrt (∫ x in ball c R, ρ x * v x ^ 2))

def l1 : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∃ C : ℝ, 0 < C ∧
    ∀ (c : E 2) ρ A, Bounds c B ρ A → ∀ L, L ≤ B → ∀ v, Subsolution c L ρ A v →
    ∀ r R : ℝ, 0 < r → r < R → R ≤ 1 →
    IntegrableOn (fun x => ρ x * v x) (ball c R) →
    Upper c r v (C / (R-r)^4 * ∫ x in ball c R, ρ x * v x)

end Specs.IndexGeometry.GEO12.MeanValue
