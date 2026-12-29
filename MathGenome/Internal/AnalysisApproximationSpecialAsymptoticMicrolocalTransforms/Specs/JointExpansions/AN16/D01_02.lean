import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.CircleAverage
import Mathlib.Analysis.InnerProductSpace.Orthogonal

noncomputable section
open MeasureTheory AN06.Fourier
open scoped InnerProductSpace
namespace JointExpansions.AN16.Geodesic

def Expected.torus : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ P : Frequency n → H n →L[ℂ] H n,
    (∀ v, Primitive v →
      (∀ (f : H n) (g : X n → ℂ), g =ᵐ[haar period n] f →
        ∀ᵐ x ∂haar period n,
          IntervalIntegrable (fun t : ℝ => g (x + orbit v (t : Param))) volume 0 period ∧
          P v f x = period⁻¹ • ∫ t in (0 : ℝ)..period, g (x + orbit v (t : Param))) ∧
      ∀ f, let S := (Submodule.span ℂ (modeL2 period n ''
          {k : Frequency n | ∑ i, k i * v i = 0})).topologicalClosure;
        P v f ∈ S ∧ f - P v f ∈ Sᗮ) ∧
    (∀ (V : Set (Frequency n)), (∀ v ∈ V, Primitive v) → ∀ f : H n,
      (∀ v ∈ V, P v f = 0) ↔
      ∀ k : Frequency n, (∃ v ∈ V, ∑ i, k i * v i = 0) → coefficient period n f k = 0) ∧
    (∀ f g : H n, (∀ v, Primitive v → P v f = P v g) → f = g) ∧
    (∀ V : Set (Frequency n), V.Finite → (∀ v ∈ V, Primitive v) →
      (¬ FiniteDimensional ℂ (↥(⨅ v ∈ V, LinearMap.ker (P v).toLinearMap))) ∧
      ∃ k : ℕ → Frequency n, Orthonormal ℂ (fun m => modeL2 period n (k m)) ∧
        ∀ m, ∀ v ∈ V, P v (modeL2 period n (k m)) = 0)

end JointExpansions.AN16.Geodesic
