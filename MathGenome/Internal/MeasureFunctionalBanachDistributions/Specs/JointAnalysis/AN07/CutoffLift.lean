import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.ProductTests
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TorusProduct
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TestComparison

noncomputable section
open TopologicalSpace P102.U4 ExpandedFA.PartIV.Periodic
namespace JointAnalysis.AN07.CutoffLiftSpec

variable {d : ℕ} {U : Opens (Space d)}

def supportCompact (χ : TestSpace ℂ U) : Compacts (Space d) :=
  ⟨tsupport χ, χ.hasCompactSupport⟩

/-- Coordinates in the unit cube for the box with lower corner o and side lengths l.
The formula extends to all ambient points and makes sense even for degenerate data. -/
def rescale (o l x : Space d) : Fin d → ℝ := fun i => (x i - o i) / l i

abbrev Family := ∀ {d : ℕ} {U : Opens (Space d)} (o l : Space d) (χ : TestSpace ℂ U),
  Smooth ℂ d →L[ℂ] FixedSupport d ℂ (supportCompact χ)

def statement : Prop :=
  ∃ A : Family,
    (∀ {d : ℕ} {U : Opens (Space d)} (o l : Space d) (χ : TestSpace ℂ U)
      (f : Smooth ℂ d) (x : Space d), A o l χ f x = χ x * lift f (rescale o l x)) ∧
    (∀ {d : ℕ} {U : Opens (Space d)} (o l : Space d) (χ : TestSpace ℂ U)
      (m : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Smooth ℂ d,
        coordinateSupSeminorm ℂ (supportCompact χ) m (A o l χ f) ≤
          C * smoothPartialSeminorm ℂ d m f) ∧
    ∀ {a b : ℕ} {U : Opens (Space a)} {V : Opens (Space b)}
      (o l : Space (a+b)) (χ : TestSpace ℂ U) (η : TestSpace ℂ V)
      (ρ : TestSpace ℂ (productOpen U V)),
      (∀ x, ρ x = χ (splitCoords a b x).1 * η (splitCoords a b x).2) →
      ∀ (f : Smooth ℂ a) (g : Smooth ℂ b) (x : Space (a+b)),
        A o l ρ (TorusProductSpec.tensor f g) x =
          A (splitCoords a b o).1 (splitCoords a b l).1 χ f (splitCoords a b x).1 *
          A (splitCoords a b o).2 (splitCoords a b l).2 η g (splitCoords a b x).2

end JointAnalysis.AN07.CutoffLiftSpec
