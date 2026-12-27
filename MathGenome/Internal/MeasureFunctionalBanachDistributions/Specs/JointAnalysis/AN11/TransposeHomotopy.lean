import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Forms
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open TopologicalSpace P102.U4 MeasureTheory Set
namespace JointAnalysis.AN11.Expected
variable {d : ℕ} {B : Opens (Space d)}

def lowKernel (θ φ : TestSpace ℂ B) (j : Fin d) (t : ℝ) (y : Space d) : ℂ :=
  (((1-t)^(d+1))⁻¹ : ℝ) • ∫ x : Space d,
    θ ((1-t)⁻¹ • (y - t • x)) * ↑(x j - y j) * φ x

def highKernel (θ φ : TestSpace ℂ B) (j : Fin d) (t : ℝ) (y : Space d) : ℂ :=
  ((t^(d+1))⁻¹ : ℝ) • ∫ a : Space d,
    θ a * ↑(y j - a j) * φ (t⁻¹ • (y - (1-t) • a))

/-- Single first-slot summand in the smooth averaged contraction, degree n+1. -/
def averagedComponent (θ : TestSpace ℂ B) (n : ℕ) (j : Fin d)
    (f : SmoothFunctions ℂ B) (x : Space d) : ℂ :=
  ∫ a : Space d, θ a * ∫ t in Icc (0:ℝ) 1,
    t^n • ((↑(x j - a j) : ℂ) * f.val (a + t • (x-a)))

def testTransformProperties (θ : TestSpace ℂ B) (n : ℕ) (j : Fin d)
    (T : TestSpace ℂ B →L[ℂ] TestSpace ℂ B) : Prop :=
  (∀ φ y, T φ y = (∫ t in Icc (0:ℝ) 1, t^n •
    (if t ≤ 1/2 then lowKernel θ φ j t y else highKernel θ φ j t y))) ∧
  (∀ φ y, lowKernel θ φ j (1/2) y = highKernel θ φ j (1/2) y) ∧
  (∀ (K : Compacts (Space d)) (hK : (K : Set (Space d)) ⊆ B),
    ∃ (L : Compacts (Space d)) (hL : (L : Set (Space d)) ⊆ B)
      (S : FixedSupport d ℂ K →L[ℂ] FixedSupport d ℂ L),
      (L : Set (Space d)) = convexHull ℝ (tsupport θ ∪ (K : Set (Space d))) ∧
      (∀ φ, T (stageInclusion ℂ hK φ) = stageInclusion ℂ hL (S φ)) ∧
      ∀ m, ∃ C : ℝ, 0 ≤ C ∧ ∀ φ,
        coordinateSupSeminorm ℂ L m (S φ) ≤ C * coordinateSupSeminorm ℂ K m φ) ∧
  (∀ (f : SmoothFunctions ℂ B) (φ : TestSpace ℂ B),
    (∫ y, f.val y * T φ y) = ∫ x, averagedComponent θ n j f x * φ x)

def transposeHomotopy : Prop :=
  ∀ {d : ℕ} {B : Opens (Space d)} (b : Space d) (r : ℝ),
    0 < r → (B : Set (Space d)) = Metric.ball b r →
    ∀ (θ : TestSpace ℂ B), (∫ a, θ a) = 1 → ∀ n : ℕ,
    ∃ (T : Fin d → TestSpace ℂ B →L[ℂ] TestSpace ℂ B)
      (R : ScalarFormValue B (n+1) →ₗ[ℂ] ScalarFormValue B n),
      (∀ j, testTransformProperties θ n j (T j)) ∧
      (∀ ω I φ, coefficientValue (R ω) I φ =
        ∑ j, coefficientValue ω (Fin.cons j I) (T j φ)) ∧
      ∀ (X : Type) [TopologicalSpace X] (u : X → ScalarFormValue B (n+1)),
        (∀ I φ, Continuous fun x => coefficientValue (u x) I φ) →
        ∀ I φ, Continuous fun x => coefficientValue (R (u x)) I φ
end JointAnalysis.AN11.Expected
