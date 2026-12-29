import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Regularity

noncomputable section
open MeasureTheory P201
open scoped ENNReal
namespace FourVolumes.EQ01.C02_02.Spec
open FluxProduct.Spec Regularity.Spec

def testing : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n) (A : Space n → Mat n)
    (u : H ℝ Ω 1) (f : Hminus1 ℝ Ω),
    (∀ i j, MemLp (fun x => A x i j) ∞ (domainMeasure Ω)) →
    ((∀ (φ : Test ℝ Ω) (w : H10 ℝ Ω),
      hZeroUnderlying Ω w = P102.U4.testToDomainLp Ω 2 φ →
      (∫ x in Ω, inner ℝ (flux A u x) (gradient φ x)) = f w) ↔
    ∀ v : H10 ℝ Ω, (∫ x in Ω, inner ℝ (flux A u x) (hGradient v.val x)) = f v)

def strongToWeak : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n) (A : Space n → Mat n)
    (a : Fin n → Fin n → W ℝ Ω 1 ∞),
    (∀ i j, ⇑(P102.U4.sobolevUnderlying (a i j)) =ᵐ[domainMeasure Ω]
      fun x => A x i j) →
    ∀ (u : H10 ℝ Ω) (w : H ℝ Ω 2), hUnderlying Ω 2 w = hZeroUnderlying Ω u →
    ∀ f : P201.Lp ℝ Ω 2,
    (∀ᵐ x ∂domainMeasure Ω, -(∑ i, ∑ j, (da (a i j) i x * d1 w j x +
      A x i j * d2 w i j x)) = f x) →
    ∀ v : H10 ℝ Ω, (∫ x in Ω, inner ℝ (flux A u.val x) (hGradient v.val x)) =
      ∫ x in Ω, f x * hZeroUnderlying Ω v x

def converse : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m+1)),
    Bornology.IsBounded (Ω : Set (Space (m+1))) → HasCkBoundary Ω 2 →
    ∀ A : Space (m+1) → Mat (m+1),
    (∀ i j, Spatial.Spec.CkUpToBoundary Ω 1 (fun x => A x i j)) →
    ∀ θ : ℝ, 0 < θ →
    (∀ x ∈ Ω, ∀ ξ : Space (m+1), θ * ‖ξ‖ ^ 2 ≤ inner ℝ (act (A x) ξ) ξ) →
    ∀ (u : H10 ℝ Ω) (f : P201.Lp ℝ Ω 2),
    (∀ v : H10 ℝ Ω, (∫ x in Ω, inner ℝ (flux A u.val x) (hGradient v.val x)) =
      ∫ x in Ω, f x * hZeroUnderlying Ω v x) →
    ∃ (w : H ℝ Ω 2) (F : Fin (m+1) → H ℝ Ω 1),
      hUnderlying Ω 2 w = hZeroUnderlying Ω u ∧
      (∀ i, ⇑(hUnderlying Ω 1 (F i)) =ᵐ[domainMeasure Ω] fun x => flux A u.val x i) ∧
      ∀ᵐ x ∂domainMeasure Ω, -(∑ i, hFirstDerivative (F i) i x) = f x

def ballExample : Prop :=
  ∀ {m : ℕ} (z : Space (m+1)) (r : ℝ), 0 < r →
    let Ω : Domain (m+1) := ⟨Metric.ball z r, Metric.isOpen_ball⟩
    ∀ A : Space (m+1) → Mat (m+1),
    ∃ g : ℝ → Space (m+1) → ℝ,
      (∀ c, Continuous (g c) ∧ (∀ x, g c x = c) ∧
        ∃ u : H ℝ Ω 1, ⇑(hUnderlying Ω 1 u) =ᵐ[domainMeasure Ω] g c ∧
          ∀ v : H10 ℝ Ω, (∫ x in Ω, inner ℝ (flux A u x) (hGradient v.val x)) = 0) ∧
      ∃ x ∈ frontier (Ω : Set (Space (m+1))), g 1 x ≠ g 0 x

end FourVolumes.EQ01.C02_02.Spec
