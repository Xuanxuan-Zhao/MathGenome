import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D04_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D04_07

open MeasureTheory Complex
open scoped RealInnerProductSpace
namespace JointExpansions.AN19

def Expected.farField : Prop :=
  ∀ (k : ℝ), 0 < k →
  ∀ (B : Set (E 3)), MeasurableSet B → Bornology.IsBounded B →
  ∀ (V : E 3 → ℂ), AEStronglyMeasurable V volume →
    (∃ C : ℝ, ∀ᵐ x ∂volume, ‖V x‖ ≤ C) →
    (∀ᵐ x ∂volume, x ∉ B → V x = 0) →
  ∀ (K M : restrictedL2 B →L[ℂ] restrictedL2 B),
    isRestrictedGreen B k K →
    (∀ v, ∀ᵐ x ∂volume.restrict B, M v x = V x * v x) →
    IsUnit (1 + K * M) →
  ∀ f : spaceL2, (∀ᵐ x ∂volume, x ∉ B → f x = 0) →
    ∃ (b : restrictedL2 B) (u g : E 3 → ℂ),
      (1 + K * M) b = K ((Lp.memLp f).restrict B |>.toLp _) ∧
      ⇑b =ᵐ[volume.restrict B] u ∧
      g =ᵐ[volume] (fun x => f x - V x * u x) ∧
      Integrable g volume ∧ (∀ x ∉ B, g x = 0) ∧
      u = greenIntegral volume k g ∧
      (∀ A : Set (E 3), MeasurableSet A → Bornology.IsBounded A →
        MemLp u 2 (volume.restrict A)) ∧
      (∀ φ : SchwartzTests 3, HasCompactSupport ⇑φ →
        testPairing u (fun x => (∑ i : Fin 3, D i (D i φ) x) - (k : ℂ)^2 * φ x) =
          testPairing g φ) ∧
      ∃ C R : ℝ, ∀ r : ℝ, R < r → ∀ w : E 3, ‖w‖ = 1 →
        ‖u (r • w) - exp (I * k * r) / (4 * Real.pi * (r : ℂ)) *
          (∫ y, exp (-I * k * (⟪w,y⟫ : ℂ)) * g y)‖ ≤ C / r^2 ∧
        ∃ d : ℂ, HasDerivAt (fun t : ℝ => u (t • w)) d r ∧
          ‖d - I * k * u (r • w)‖ ≤ C / r^2

end JointExpansions.AN19
