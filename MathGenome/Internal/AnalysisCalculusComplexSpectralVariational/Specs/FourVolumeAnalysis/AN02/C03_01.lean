import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.D01_01
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped ContDiff

namespace Specs.FourVolumeAnalysis.AN02

/-- AN02-C03-01. The upper bound allows smooth order and excludes analytic order.
The open source and target of e are the coordinate neighborhoods X and Y. -/
def euclidean_inverse_function : Prop :=
  ∀ {n : ℕ} {r : WithTop ℕ∞}, 1 ≤ r → r ≤ ∞ →
    ∀ (U : Set (EuclideanSpace ℝ (Fin n)))
      (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (a : EuclideanSpace ℝ (Fin n)), IsOpen U → a ∈ U →
      ContDiffOn ℝ r F U → Function.Bijective (fderiv ℝ F a) →
      ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
        (e : _ → _) = F ∧ a ∈ e.source ∧ e.source ⊆ U ∧ F a ∈ e.target ∧
        (∀ x ∈ e.source, e.symm (F x) = x) ∧
        (∀ y ∈ e.target, F (e.symm y) = y) ∧
        ContDiffOn ℝ r F e.source ∧ ContDiffOn ℝ r e.symm e.target ∧
        (∀ y ∈ e.target, fderiv ℝ e.symm y = (fderiv ℝ F (e.symm y)).inverse) ∧
        (∀ x ∈ e.source, (fderiv ℝ F x).IsInvertible)

end Specs.FourVolumeAnalysis.AN02
