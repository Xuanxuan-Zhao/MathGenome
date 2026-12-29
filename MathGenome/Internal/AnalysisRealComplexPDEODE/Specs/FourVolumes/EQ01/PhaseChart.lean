import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Symbols
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Polynomial.Degree.Lemmas

noncomputable section
namespace FourVolumes.EQ01.PhaseChart.Spec
open Spatial.Spec Symbols.Spec

/-- Pointwise polynomial identity, with complex parameter (including real λ). -/
def Phase : Prop :=
  ∀ {n N M m : ℕ} (A : Coefficients ℂ n N M m) (x : Space n)
    (φ : Space n → ℝ) (a : Space n → Fin N → ℂ),
    ContDiffAt ℝ m φ x → (∀ j, ContDiffAt ℝ m (fun z => a z j) x) →
    ∀ i, ∃ p : Polynomial ℂ, p.natDegree ≤ m ∧
      p.coeff m = (principalSymbol A x (gradient φ x)).mulVec (a x) i ∧
      ∀ t : ℂ, p.eval t = Complex.exp (-(Complex.I * t * φ x)) *
        action A (fun z j => a z j * Complex.exp (Complex.I * t * φ z)) x i

/-- Components of the pullback covector, in the standard coordinate basis. -/
def pull {n : ℕ} (κ : Space n → Space n) (x η : Space n) : Space n :=
  WithLp.toLp 2 fun j => ∑ k, η k * fderiv ℝ κ x (P102.U4.coordinateVector n j) k

/-- Local transformation law. S sends new input components to old ones,
T sends old output components to new ones. The law holds even for singular
frame matrices and noninvertible maps. The coefficient family is indexed
by the old point, so in a chart the new coefficients are B ∘ κ⁻¹. -/
def Chart : Prop :=
  ∀ {n N M m : ℕ} (A : Coefficients ℂ n N M m) (κ : Space n → Space n)
    (S : Space n → Matrix (Fin N) (Fin N) ℂ) (T : Space n → Matrix (Fin M) (Fin M) ℂ),
    ∃ B : Coefficients ℂ n N M m, ∀ x, ContDiffAt ℝ m κ x →
      (∀ i j, ContDiffAt ℝ m (fun z => S z i j) x) →
      (∀ u : Space n → Fin N → ℂ, (∀ j, ContDiffAt ℝ m (fun z => u z j) (κ x)) →
        action (fun _ => B x) u (κ x) =
          (T x).mulVec (action A (fun z => (S z).mulVec (u (κ z))) x)) ∧
      ∀ η, principalSymbol (fun _ => B x) (κ x) η =
        T x * principalSymbol A x (pull κ x η) * S x
end FourVolumes.EQ01.PhaseChart.Spec
