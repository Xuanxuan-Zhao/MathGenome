import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpExpand

open Filter LocalUniformity
open LocalUniformity.SpRecordsSpec LocalUniformity.SpExpandSpec

namespace OrdinaryV89.SpectralExpansionSpec

/-- The terminal scale, positional mixing, and maximizing-set estimates of
the companion's Section 8 at the exponent fixed in paper Sections 27–28.
The size and density bounds for a maximizing set precede the cutoff envelope. -/
def expansionStatement.{a,u,v,w,z} : Prop :=
  ∀ (D k : ℕ), 1 ≤ D → 1 ≤ k →
    ∃ bg : ℝ, SpScaleSpec.IsGraphExponent D delta0 bg ∧
    ∀ {ι : Type a} (l : Filter ι) (X : ι → ℝ) (bStar B : ℝ),
      Tendsto X l atTop → bg + 2 ≤ bStar → bStar < B →
    ∀ {H : ι → NilpotentLieGroup.{u,v}} {k' d : ι → ℕ}
      {M : ∀ i, FilteredNilmanifold (H i) (k' i)}, (∀ i, d i ≤ D) →
    ∀ (C : PositionBounds) {V : ι → Type w} {E : ι → Type z}
      [∀ i, Fintype (V i)] [∀ i, Fintype (E i)]
      (G : ∀ i, ComparisonGraph (M i) (d i) (V i) (E i) C),
      SpScaleSpec.IsLogarithmicScale l X (fun i => (G i).Y) →
      SpScaleSpec.HasFixedLogPowerSize l X (fun i => (G i).windows.length) →
      (∃ cₕ : ℝ, 0 < cₕ ∧ ∀ᶠ i in l,
        SpScaleSpec.L (X i) ^ bStar / 2 ≤ (G i).T ∧
        (G i).T ≤ SpScaleSpec.L (X i) ^ B ∧
        cₕ * SpScaleSpec.L (X i) ^ (10 * B + 2) ≤ (G i).windows.length) →
    ∀ Q : ℝ, 0 < Q →
      (∀ᶠ i in l, ((G i).J₀ : ℝ) ≤ SpScaleSpec.spectralEnvelope Q (X i)) →
      (∀ᶠ i in l,
        (Real.log (graphScale (G i))) ^ bg ≤ (G i).T ∧
        (G i).T ^ (10 : ℕ) ≤ (G i).windows.length ∧
        (Real.log (graphScale (G i))) ^ (1000 : ℝ) ≤ (primeCount (G i).T : ℝ)) ∧
      SpScaleSpec.GramRequirement l D delta0 (fun i => Real.log (graphScale (G i)))
        (fun i => (G i).T) ∧
      ∃ Cmix : ι → ℝ, SpScaleSpec.IsSpectralBound l X Cmix ∧
        (∀ᶠ i in l, 0 < Cmix i ∧ mixingEstimate (G i) (Cmix i)) ∧
      ∀ (K : ℝ) (d₀ : ι → ℝ),
        (∀ᶠ i in l,
          graphScale (G i) / SpScaleSpec.spectralEnvelope Q (X i) ≤
            (Fintype.card (V i) : ℝ) ∧
          (Fintype.card (V i) : ℝ) ≤ K * graphScale (G i) ∧
          (SpScaleSpec.spectralEnvelope Q (X i))⁻¹ ≤ d₀ i ∧
          d₀ i ≤ density (G i) Finset.univ) →
      ∃ cStar dStar : ι → ℝ,
        SpScaleSpec.IsSpectralBound l X (fun i => (cStar i)⁻¹) ∧
        SpScaleSpec.IsSpectralBound l X (fun i => (dStar i)⁻¹) ∧
      ∀ Q₁ : ℝ, 0 < Q₁ → ∀ᶠ i in l, 0 < cStar i ∧ 0 < dStar i ∧
        ∀ c₁ : ℝ, (SpScaleSpec.spectralEnvelope Q₁ (X i))⁻¹ ≤ c₁ →
          c₁ ≤ (Fintype.card (V i) : ℝ) / graphScale (G i) →
          ∃ U : Finset (V i), expandingSet (G i) c₁ (cStar i) (dStar i) U

end OrdinaryV89.SpectralExpansionSpec
