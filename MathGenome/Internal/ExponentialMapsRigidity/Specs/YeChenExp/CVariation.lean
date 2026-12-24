import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CChainDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section

open Set MeasureTheory

namespace Specs.YeChenExp.CVariation

open Base (T)
open CChainDef
open Geometry (green conformalRadius)

/-- The integrated identities hold up to both endpoints, including intervals
of length zero. The radius is the regular diagonal quantity. -/
def ChainVariationEndpoints (U : ℝ → Set ℂ) (J : ℝ) (ν : ChainDrivingKernel) : Prop :=
  ∀ A B : ℝ, 0 ≤ A → A ≤ B → B ≤ J → ∀ x ∈ U B,
    let radiusRate := fun K => ∫ ξ : T, (chainPoissonKernel (chainChart U K x) ξ.val) ^ 2 ∂ν K
    IntervalIntegrable radiusRate volume A B ∧
    Real.log (conformalRadius (U A) x) - Real.log (conformalRadius (U B) x) =
      (∫ K in A..B, radiusRate K) ∧
    ∀ y ∈ U B, x ≠ y →
      let greenRate := fun K => ∫ ξ : T,
        chainPoissonKernel (chainChart U K x) ξ.val *
          chainPoissonKernel (chainChart U K y) ξ.val ∂ν K
      IntervalIntegrable greenRate volume A B ∧
      (green (U A) x y).toReal - (green (U B) x y).toReal = ∫ K in A..B, greenRate K

/-- Lemma 8.2, including the centered Green identity with its single
Poisson factor. All marked derivatives use a common exceptional null set. -/
def exists_chainVariation_type : Prop :=
  ∀ {n : ℕ} (Ω : Fin (n + 1) → Set ℂ), IsFiniteDomainChain Ω →
    ∃ (U : ℝ → Set ℂ) (ν : ChainDrivingKernel),
      IsChainInterpolation Ω U ∧ HasChainVariation U (chainEndTime Ω) ν ∧
      (∀ f : T → ℝ, Continuous f → Measurable (fun K => ∫ ξ, f ξ ∂ν K)) ∧
      ChainVariationEndpoints U (chainEndTime Ω) ν ∧
      ∀ᵐ K ∂chainTimeMeasure (chainEndTime Ω),
        ∀ A B : ℝ, 0 ≤ A → A < B → B ≤ chainEndTime Ω → K ∈ Ioo A B →
          ∀ y ∈ U B, y ≠ 0 →
            HasDerivAt (fun t => (green (U t) 0 y).toReal)
              (-(∫ ξ : T, chainPoissonKernel (chainChart U K y) ξ.val ∂ν K)) K

end Specs.YeChenExp.CVariation
