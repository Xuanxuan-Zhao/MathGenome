import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ActionWeakVariation
open MeasureTheory Set
open scoped ContDiff
namespace IndexGeometry.GEO12.ActionVariation
def MomentumSmooth : Prop :=
  ∀ (n : ℕ) (l r : ℝ) (O : Set (Fin n → ℝ))
    (G : ℝ × (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ × (Fin n → ℝ) → ℝ) (q : ℝ → Fin n → ℝ),
    l < r → IsOpen O →
    (∀ x ∈ Icc l r ×ˢ O, ∀ i j, G x i j = G x j i) →
    (∀ x ∈ Icc l r ×ˢ O, ∀ w : Fin n → ℝ, w ≠ 0 →
      0 < ∑ i, ∑ j, G x i j * w i * w j) →
    (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (Icc l r ×ˢ O)) →
    ContDiffOn ℝ ∞ U (Icc l r ×ˢ O) →
    AbsolutelyContinuousOnInterval q l r → MapsTo q (Icc l r) O →
    MemLp (deriv q) 2 (volume.restrict (Icc l r)) →
    (∀ i : Fin n,
      IntervalIntegrable (fun s => force G U s (q s) (deriv q s) i) volume l r ∧
      ∃ C : ℝ, ∀ᵐ s ∂volume.restrict (Icc l r),
        momentum G s (q s) (deriv q s) i =
          C + ∫ u in l..s, force G U u (q u) (deriv q u) i) →
    ContDiffOn ℝ ∞ q (Icc l r) ∧
    ∃ V : ℝ → Fin n → ℝ, ContDiffOn ℝ ∞ V (Icc l r) ∧
      ∀ s ∈ Icc l r, HasDerivWithinAt q (V s) (Icc l r) s ∧
        ∀ i, HasDerivWithinAt (fun u => momentum G u (q u) (V u) i)
          (force G U s (q s) (V s) i) (Icc l r) s
end IndexGeometry.GEO12.ActionVariation
