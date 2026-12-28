import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Forms

open D04 MeasureTheory
open scoped ContDiff
namespace Specs.FourVolumeAnalysis.AN17

def boxPrimitive : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (I : Fin n → Set ℝ),
    (∀ i, IsOpen (I i)) → (∀ i, Convex ℝ (I i)) →
    ∀ (a : E n → ℝ), ContDiff ℝ ∞ a → HasCompactSupport a →
    tsupport a ⊆ {x | ∀ i, x i ∈ I i} → (∫ x, a x) = 0 →
    ∃ V : Fin n → E n → ℝ,
      (∀ i, ContDiff ℝ ∞ (V i)) ∧ (∀ i, HasCompactSupport (V i)) ∧
      (∀ i, tsupport (V i) ⊆ {x | ∀ j, x j ∈ I j}) ∧
      ∀ x, ∑ i, fderiv ℝ (V i) x (standardBasis n i) = a x

end Specs.FourVolumeAnalysis.AN17
