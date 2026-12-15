import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineGates
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineGroups
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingModel

open Filter MeasureTheory
open scoped Topology

namespace OrdinaryV89.AffineThinningSpec

open AffineCentreSpec AffineGatesSpec AffineGroupsSpec CodingModelSpec

/-- Lemma 18.3. The deterministic partition varies with the window, while the
window parameter and the list of readings are fixed. The Haar bound is uniform
over admissible intervals for each fixed reciprocal-mass constant. Each prefix
expectation uses one fixed observable, which can depend on the whole sample. -/
def samplingLawsStatement : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 10 →
    ∃ Λ : ℝ, 10 < Λ ∧
      ∀ lam : ℝ, Λ ≤ lam → ∀ massConstant : ℝ, 0 < massConstant →
        ∀ {Ω : Type*} [MeasurableSpace Ω] (model : PrefixModel Ω)
          (r : ℕ), 0 < r → ∀ (readings : Fin r → Reading)
          (partitions : ∀ Y : ℝ, PrimePartition (primeWindow lam Y) r (extraCount lam)),
          (∀ i, Tendsto (fun Y => reciprocalSum ((partitions Y).groups i)) atTop
            (𝓝 (beta lam r))) →
          let c := gateConstant lam r
          let μ := model.M ⟨1, by norm_num⟩
          (∀ ε : ℝ, 0 < ε → ∀ᶠ Y in atTop, ∀ T₀ : ℝ,
            intervalMassBound massConstant lam Y T₀ →
            let P := primeWindow lam Y
            let E := divisorSet P (productLength Y) T₀
            let b := cutoffCount lam
            (∫ z in {z | gateAverage (partitions Y) readings E b z < c / 2},
              centreWeight E P b z ∂ProfiniteInt.haar) ≤ η / 10 + ε) ∧
          (∀ F : Ω → ℝ, AEMeasurable F μ →
            (∃ C : ℝ, ∀ᵐ x ∂μ, ‖F x‖ ≤ C) →
            Tendsto (fun Y => ∫ x, F x * gate (partitions Y) readings (model.z x) ∂μ)
              atTop (𝓝 (c * ∫ x, F x ∂μ))) ∧
          (∀ F : Ω → ℂ, AEMeasurable F μ →
            (∃ C : ℝ, ∀ᵐ x ∂μ, ‖F x‖ ≤ C) →
            Tendsto (fun Y => ∫ x, F x * (gate (partitions Y) readings (model.z x) : ℂ) ∂μ)
              atTop (𝓝 ((c : ℂ) * ∫ x, F x ∂μ)))

end OrdinaryV89.AffineThinningSpec
