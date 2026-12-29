import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

noncomputable section
open scoped ContDiff
namespace A056.Separated

abbrev Jet (n : ℕ) := ℝ × ℝ × (E n →L[ℝ] ℝ) × (E n →L[ℝ] E n →L[ℝ] ℝ)
variable {n : ℕ}

def jet (f : ℝ × E n → ℝ) (z : ℝ × E n) : Jet n :=
  (f z, deriv (fun s => f (s,z.2)) z.1,
    fderiv ℝ (fun y => f (z.1,y)) z.2,
    fderiv ℝ (fderiv ℝ (fun y => f (z.1,y))) z.2)

/-- Product rule for a separated summand, in value, time, space, Hessian order. -/
def productJet (a : ℝ → ℝ) (g : E n → ℝ) (z : ℝ × E n) : Jet n :=
  (a z.1 * g z.2, deriv a z.1 * g z.2, a z.1 • fderiv ℝ g z.2,
    a z.1 • fderiv ℝ (fderiv ℝ g) z.2)

/-- Any open time domain, including Ioo a b and Ioi 0. Tests are extended by zero.
The span gives finite linear combinations with identical coefficients in all slots. -/
def Spec : Prop :=
  ∀ {n : ℕ} {U : Set ℝ}, IsOpen U → ∀ f : ℝ × E n → ℝ,
    ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U ×ˢ Set.univ →
    ∃ T : Set ℝ, ∃ X : Set (E n), IsCompact T ∧ T ⊆ U ∧ IsCompact X ∧
      tsupport f ⊆ T ×ˢ X ∧ ∀ ε : ℝ, 0 < ε →
      ∃ J ∈ Submodule.span ℝ {j : ℝ × E n → Jet n |
        ∃ (a : ℝ → ℝ) (g : E n → ℝ), ContDiff ℝ ∞ a ∧ tsupport a ⊆ T ∧
          ContDiff ℝ ∞ g ∧ tsupport g ⊆ X ∧ j = productJet a g},
        ∀ z, dist (J z) (jet f z) < ε
end A056.Separated
