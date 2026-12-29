import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.FluxProduct
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.BoundaryCharts

noncomputable section
open MeasureTheory P201 FourVolumes.EQ01.FluxProduct.Spec
namespace FourVolumes.EQ01.Regularity.Spec

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev act {n : ℕ} (a : Mat n) (v : Space n) : Space n :=
  WithLp.toLp 2 fun i => ∑ j, a i j * v j
abbrev skewPart {n : ℕ} (a : Mat n) : Mat n := fun i j => (a i j - a j i) / 2

def converse : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m+1)),
    Bornology.IsBounded (Ω : Set (Space (m+1))) → HasCkBoundary Ω 2 →
    ∀ A : Space (m+1) → Mat (m+1),
    (∀ i j, Spatial.Spec.CkUpToBoundary Ω 1 (fun x => A x i j)) →
    ∀ θ : ℝ, 0 < θ →
    (∀ x ∈ Ω, ∀ ξ : Space (m+1), θ * ‖ξ‖ ^ 2 ≤ inner ℝ (act (A x) ξ) ξ) →
    ∃ C : ℝ, 0 < C ∧ ∀ (u : H10 ℝ Ω) (f : P201.Lp ℝ Ω 2),
    (∀ v : H10 ℝ Ω, (∫ x in Ω, inner ℝ (flux A u.val x) (hGradient v.val x)) =
      ∫ x in Ω, f x * hZeroUnderlying Ω v x) →
    ∃ (b : P201.Lp ℝ Ω 2) (w : H ℝ Ω 2) (F : Fin (m+1) → H ℝ Ω 1),
      (⇑b =ᵐ[domainMeasure Ω] drift (fun x => skewPart (A x)) u.val) ∧
      hUnderlying Ω 2 w = hZeroUnderlying Ω u ∧
      ‖w‖ ≤ C * (‖f + b‖ + ‖u‖) ∧
      (∀ i, ⇑(hUnderlying Ω 1 (F i)) =ᵐ[domainMeasure Ω] fun x => flux A u.val x i) ∧
      ∀ᵐ x ∂domainMeasure Ω, -(∑ i, hFirstDerivative (F i) i x) = f x

end FourVolumes.EQ01.Regularity.Spec
