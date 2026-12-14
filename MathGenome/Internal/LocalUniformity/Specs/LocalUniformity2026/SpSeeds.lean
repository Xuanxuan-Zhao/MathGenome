import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpRecords

open Filter

namespace LocalUniformity.SpSeedsSpec

open SpRecordsSpec SpRelationSpec

universe u v w z

/-- The seed labels and the vertices they seed, with the same diameter and
minimum cluster size for all the witnesses. Every cluster lies within `U`. -/
def HasSeeds {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold N k} {C : PositionBounds}
    {V : Type w} {E : Type z} [Fintype V] [Fintype E]
    (G : ComparisonGraph X d V E C) (U : Finset V) (R : ℝ) (K : ℕ) : Prop :=
  let P := (primeCount G.T : ℝ)
  ∃ D₀ : ℝ, G.diameter ≤ D₀ ∧ D₀ ≤ R ^ K ∧
    ∃ labels : Finset ℕ, labels ⊆ bandPrimes G.T ∧ P / R ^ K ≤ (labels.card : ℝ) ∧
      ∀ ℓ ∈ labels, ∃ A : Finset V, A ⊆ U ∧ (U.card : ℝ) / R ^ K ≤ (A.card : ℝ) ∧
        ∀ a ∈ A, ∃ cluster : Finset (V × ℕ),
          (a, ℓ) ∈ cluster ∧ (∀ b ∈ cluster, b.1 ∈ U) ∧
          P / R ^ K ≤ (cluster.card : ℝ) ∧
          IsCluster G.windows G.basis G.lattice G.T D₀ cluster

/-- An envelope (R) bounds the initial data and the reciprocal of the
density lower bound. The common exponent in the conclusion is structural.
The envelope and the witnesses are independent of the later cutoff. -/
def producingSeedsStatement.{a,b,c,e,f} : Prop :=
  ∀ k d : ℕ, ∃ K : ℕ, 0 < K ∧
    ∀ {ι : Type f} (l : Filter ι) (x Y h T R : ι → ℝ),
      Tendsto x l atTop →
      SpScaleSpec.IsLogarithmicScale l x Y →
      SpScaleSpec.HasFixedLogPowerSize l x h →
      SpScaleSpec.IsSpectralBound l x R →
      (∀ᶠ j in l, 2 ≤ R j ∧ 0 < T j ∧ T j ^ (10 : ℕ) ≤ h j ∧
        SpScaleSpec.S (Y j) (h j) ^ (1000 : ℕ) ≤ (primeCount (T j) : ℝ)) →
      ∀ᶠ j in l,
        ∀ {N : NilpotentLieGroup.{a,b}} {X : FilteredNilmanifold N k} {C : PositionBounds}
          {V : Type c} {E : Type e} [Fintype V] [Fintype E]
          (G : ComparisonGraph X d V E C) (U : Finset V) (H δ : ℝ),
          G.Y = Y j → G.windows.length = h j → G.T = T j →
          GridDSpec.ControlledModel X G.lattice G.basis H →
          H ≤ R j → G.diameter ≤ R j → (G.J₀ : ℝ) ≤ R j →
          1 / R j ≤ δ → δ ≤ density G U →
          HasSeeds G U (R j) K

end LocalUniformity.SpSeedsSpec
