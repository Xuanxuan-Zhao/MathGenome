import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpReach

open Filter LocalUniformity

namespace OrdinaryV89.SpectralReachSpec

open SpRecordsSpec SpExpandSpec SpReachSpec SpScaleSpec

/-- Uniform bounds on surviving cuts and the number of layers needed to reach
all but a prescribed small proportion, at the strip exponent of the adopted paper. -/
def reachStatement.{a,u,v,w,z} : Prop :=
  ∃ Cabs : ℝ, 0 < Cabs ∧
  ∀ (D k : ℕ), 1 ≤ D → 1 ≤ k →
    ∃ bg : ℝ, IsGraphExponent D delta0 bg ∧
    ∀ {ι : Type a} (l : Filter ι) (X : ι → ℝ) (bStar B : ℝ),
      Tendsto X l atTop → bg + 2 ≤ bStar → bStar < B →
    ∀ {H : ι → NilpotentLieGroup.{u,v}} {k' d : ι → ℕ}
      {M : ∀ i, FilteredNilmanifold (H i) (k' i)}, (∀ i, d i ≤ D) →
    ∀ (C : PositionBounds) {V : ι → Type w} {E : ι → Type z}
      [∀ i, Fintype (V i)] [∀ i, Fintype (E i)]
      (G : ∀ i, ComparisonGraph (M i) (d i) (V i) (E i) C),
      IsLogarithmicScale l X (fun i => (G i).Y) →
      HasFixedLogPowerSize l X (fun i => (G i).windows.length) →
      (∃ cₕ : ℝ, 0 < cₕ ∧ ∀ᶠ i in l,
        L (X i) ^ bStar / 2 ≤ (G i).T ∧ (G i).T ≤ L (X i) ^ B ∧
        cₕ * L (X i) ^ (10 * B + 2) ≤ (G i).windows.length) →
    ∀ Q : ℝ, 0 < Q →
      (∀ᶠ i in l, ((G i).J₀ : ℝ) ≤ spectralEnvelope Q (X i)) →
      ∃ Cmix : ι → ℝ, IsSpectralBound l X Cmix ∧
        (∀ᶠ i in l, 0 < Cmix i ∧ mixingEstimate (G i) (Cmix i)) ∧
      ∀ (K : ℝ) (d₀ : ι → ℝ),
        (∀ᶠ i in l,
          graphScale (G i) / spectralEnvelope Q (X i) ≤ (Fintype.card (V i) : ℝ) ∧
          (Fintype.card (V i) : ℝ) ≤ K * graphScale (G i) ∧
          (spectralEnvelope Q (X i))⁻¹ ≤ d₀ i ∧ d₀ i ≤ density (G i) Finset.univ) →
      ∃ cStar dStar : ι → ℝ,
        IsSpectralBound l X (fun i => (cStar i)⁻¹) ∧
        IsSpectralBound l X (fun i => (dStar i)⁻¹) ∧
      ∀ (c₀ : ι → ℝ) (Q₀ : ℝ), 0 < Q₀ →
        (∀ᶠ i in l, (spectralEnvelope Q₀ (X i))⁻¹ ≤ c₀ i) →
        ∃ (t₀ c₁ : ι → ℝ) (Qt Q₁ P : ℝ), 0 < Qt ∧ 0 < Q₁ ∧ 0 < P ∧
        ∀ᶠ i in l,
          0 < cStar i ∧ 0 < dStar i ∧
          (spectralEnvelope Qt (X i))⁻¹ ≤ t₀ i ∧
          (spectralEnvelope Q₁ (X i))⁻¹ ≤ c₁ i ∧
          2 * Cmix i * t₀ i * K ≤ dStar i / 4 ∧
          c₁ i < min (cStar i * min (c₀ i) (t₀ i) / 2)
            ((Fintype.card (V i) : ℝ) / graphScale (G i)) ∧
          (∃ U : Finset (V i), expandingSet (G i) (c₁ i) (cStar i) (dStar i) U) ∧
          ∀ U : Finset (V i), expandingSet (G i) (c₁ i) (cStar i) (dStar i) U →
            2 * Cmix i * t₀ i * (U.card : ℝ) / graphScale (G i) ≤ density (G i) U / 4 ∧
            ∃ L₀ : ℕ,
              (L₀ : ℝ) ≤ Cabs * (1 + Real.log
                (2 * max 1 ((U.card : ℝ) / graphScale (G i)) / c₁ i)) ∧
              (L₀ : ℝ) ≤ tStar (X i) ^ P ∧
              layerBounds (G i) U (c₀ i) (t₀ i) (c₁ i) L₀

end OrdinaryV89.SpectralReachSpec
