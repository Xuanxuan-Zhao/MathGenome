import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.HalfDensity
import MathGenome.Internal.FourierSobolev.P102.Trace.FlatZeroTrace

noncomputable section
open MeasureTheory
namespace JointExpansions.AN19.Flat
open P102.U4 P102.Trace

def representsSlices {n : ℕ} (u : H1 n) (S : ℝ → ySpace n) : Prop :=
  ContinuousOn S (Set.Ici 0) ∧
  ∀ᵐ t ∂halfLine, ⇑(S t) =ᵐ[volume] fun y => u.val.1 (Flat.point y t)

def Expected.physicalTrace : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ u : H1 n,
    ∃ (S : ℝ → ySpace n) (w : HalfSobolev n ℂ 2) (B : ℝ → BoundaryLp n ℂ 2)
      (e : E n ≃ᵐ Boundary n),
      representsSlices u S ∧ sobolevUnderlying w = u.val.1 ∧
      (∀ i, sobolevDerivative w ⟨{i}, by simp⟩ = u.val.2 i) ∧
      MeasurePreserving e volume volume ∧
      (∀ y t, P102.Trace.point n (e y) t = Flat.point y t) ∧
      (∀ t, ⇑(S t) =ᵐ[volume] fun y => B t (e y)) ∧
      IsSliceRepresentative w B ∧ HasVerticalBoundaryValues w (B 0) ∧
      (S 0 = 0 → IsHalfSpaceTestLimit w)

/-- Continuous H^(1/2) in angular Fourier coordinates, before multiplying
by the constant (2π)^(-n/2) in the Sobolev norm. -/
def Expected.weightedTrace : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∃ T : ySpace n ≃L[ℂ] ySpace n, isYTransform T ∧
    ∀ (u : H1 n) (S : ℝ → ySpace n), representsSlices u S →
    ∃ W : ℝ → ySpace n, ContinuousOn W (Set.Ici 0) ∧
      ∀ t : ℝ, 0 ≤ t →
        ⇑(W t) =ᵐ[volume] sobolevWeight (1/2) (T (S t)) ∧
        ‖W t‖ ^ 2 ≤ (2 * Real.pi)^n * h1Norm u ^ 2

end JointExpansions.AN19.Flat
