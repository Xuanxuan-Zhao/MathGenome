import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.HalfTrace
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D01_05

noncomputable section
open MeasureTheory Filter
namespace JointExpansions.AN19.Flat

/-- Homogeneous solutions with the tangential transform and endpoint
representatives supplied by the trace theorem. -/
def Expected.halfUniqueness : Prop :=
  ∀ {n : ℕ} (T : ySpace n ≃L[ℂ] ySpace n), isYTransform T →
    (∀ a, ‖T a‖ ^ 2 = (2 * Real.pi)^n * ‖a‖ ^ 2) →
    ∀ (u : H2 n) (a b : ySpace n) (F G H : E n → ℝ → ℂ),
    weakL u = 0 → firstSlices T u.val.1 F G →
    hasYTransform T (u.val.2 (Fin.last n) (Fin.last n)) H →
    (∀ᵐ η, weakTime (G η) (H η) ∧
      sliceEndpoint (F η) (G η) (T a η) ∧ sliceEndpoint (G η) (H η) (-(T b η))) →
    (∀ᵐ η, F η =ᵐ[halfLine] Boundary.mode (kappa η) (T a η) ∧
      T b η = (kappa η : ℂ) * T a η) ∧
    (a = 0 → u.val.1.val.1 = 0) ∧
    ∀ β : ℝ, 0 ≤ β → b + (β : ℂ) • a = 0 → u.val.1.val.1 = 0

end JointExpansions.AN19.Flat
