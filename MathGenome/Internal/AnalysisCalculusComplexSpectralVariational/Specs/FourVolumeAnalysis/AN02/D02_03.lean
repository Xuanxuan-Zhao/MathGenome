import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set
namespace Specs.FourVolumeAnalysis.AN02

def leibnizMovingEndpoints : Prop :=
  ∀ {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {I : Set ℝ} {P : Set (EuclideanSpace ℝ (Fin m))},
    IsOpen I → OrdConnected I → IsOpen P →
    ∀ (f : ℝ → EuclideanSpace ℝ (Fin m) → F)
      (A : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] F),
    ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin m) => f z.1 z.2) (I ×ˢ P) →
    ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin m) => A z.1 z.2) (I ×ˢ P) →
    (∀ t ∈ I, ∀ p ∈ P, HasFDerivAt (f t) (A t p) p) →
    ∀ (a b : EuclideanSpace ℝ (Fin m) → ℝ),
    ContDiffOn ℝ 1 a P → ContDiffOn ℝ 1 b P → MapsTo a P I → MapsTo b P I →
    let Φ := fun p => ∫ t in a p..b p, f t p
    ContDiffOn ℝ 1 Φ P ∧ ∀ p ∈ P, ∀ h,
      fderiv ℝ Φ p h = (∫ t in a p..b p, A t p h) +
        (fderiv ℝ b p h) • f (b p) p - (fderiv ℝ a p h) • f (a p) p

end Specs.FourVolumeAnalysis.AN02
