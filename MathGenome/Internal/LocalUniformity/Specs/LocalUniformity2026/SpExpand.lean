import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpRecords
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Budget
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PositionalMixing

open Filter

namespace LocalUniformity.SpExpandSpec

open SpRecordsSpec
open scoped Classical

noncomputable section

variable {H : NilpotentLieGroup} {k d : ℕ} {M : FilteredNilmanifold H k}
  {V E : Type*} [Fintype V] [Fintype E] {C : PositionBounds}

def graphScale (G : ComparisonGraph M d V E C) : ℝ :=
  SpScaleSpec.N G.Y G.windows.length

def mixingEstimate (G : ComparisonGraph M d V E C) (Cmix : ℝ) : Prop :=
  ∀ A B : Finset V,
    (edgeCount G.incidence A B : ℝ) ≤ Cmix * (primeCount G.T : ℝ) ^ 2 *
      ((A.card : ℝ) * B.card / graphScale G +
        Real.log (graphScale G) ^ (-40 : ℝ) * Real.sqrt ((A.card : ℝ) * B.card))

/-- The maximization and its density, cut, and deletion conclusions. -/
def expandingSet (G : ComparisonGraph M d V E C) (c₁ cStar dStar : ℝ)
    (U : Finset V) : Prop :=
  c₁ * graphScale G ≤ (U.card : ℝ) ∧
  (∀ A : Finset V, c₁ * graphScale G ≤ (A.card : ℝ) →
    density G A * (graphScale G / A.card) ^ (1 / 3 : ℝ) ≤
      density G U * (graphScale G / U.card) ^ (1 / 3 : ℝ)) ∧
  cStar * graphScale G ≤ (U.card : ℝ) ∧ dStar ≤ density G U ∧
  (∀ A ⊆ U, c₁ * graphScale G ≤ (A.card : ℝ) →
    density G A ≤ density G U * ((A.card : ℝ) / U.card) ^ (1 / 3 : ℝ)) ∧
  (∀ A B : Finset V, Disjoint A B → A ∪ B = U →
    c₁ * graphScale G ≤ (A.card : ℝ) → c₁ * graphScale G ≤ (B.card : ℝ) →
    (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))) / 2 * density G U *
      min (A.card : ℝ) (B.card : ℝ) * (primeCount G.T : ℝ) ^ 2 ≤
      (edgeCount G.incidence A B : ℝ)) ∧
  (∀ A ⊆ U, c₁ * graphScale G ≤ (A.card : ℝ) →
    density G U * ((U.card : ℝ) - A.card) * (primeCount G.T : ℝ) ^ 2 ≤
      (edgeCount G.incidence U U : ℝ) - edgeCount G.incidence A A)

/-- Section 8, equations (mixterminal), (maxset) and (expansion).
The spectral envelopes may increase between estimates. The size and density
bounds are chosen before the cutoff, which may move within its spectral range.
Each graph has its own filtered nilmanifold. The positional and scale bounds
are uniform over the family. -/
def expansionStatement.{a,u,v,w,z} : Prop :=
  ∀ (D k : ℕ) (Δ : ℝ), SpScaleSpec.StructuralParametersAdmissible D k Δ →
    Δ ≤ WidthSpec.delta →
    ∃ bg : ℝ, SpScaleSpec.IsGraphExponent D Δ bg ∧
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

end

end LocalUniformity.SpExpandSpec
