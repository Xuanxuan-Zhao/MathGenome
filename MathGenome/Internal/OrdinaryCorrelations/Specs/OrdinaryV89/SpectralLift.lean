import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Lift

open Filter LocalUniformity

namespace OrdinaryV89.SpectralLiftSpec

open SpScaleSpec SpRecordsSpec SpExpandSpec LiftSpec

/-- Uniform spectral lifting at the strip exponent of the adopted paper.
Here `IndexedLift` includes the common obstruction cutoff, the pre-pruning
intersection, the integral corrections with the original edge errors, and
the nonempty minimum-degree subgraph. -/
def liftingStatement.{a,u,v,w,z} : Prop :=
  ∀ (D kMax : ℕ), 1 ≤ D → 1 ≤ kMax →
    ∃ bg : ℝ, IsGraphExponent D delta0 bg ∧
    ∀ {ι : Type a} (l : Filter ι) (x : ι → ℝ) (bStar B : ℝ),
      Tendsto x l atTop → bg + 2 ≤ bStar → bStar < B →
    ∀ (shape : ι → Fin kMax × Fin (D + 1))
      {N : ι → NilpotentLieGroup.{u,v}}
      {X : ∀ j, FilteredNilmanifold (N j) ((shape j).1.val + 1)}
      {V : ι → Type w} {E : ι → Type z} [∀ j, Fintype (V j)] [∀ j, Fintype (E j)]
      {C : PositionBounds} (G : ∀ j, ComparisonGraph (X j) (shape j).2.val (V j) (E j) C)
      (H : ι → ℝ),
      IsLogarithmicScale l x (fun j => (G j).Y) →
      HasFixedLogPowerSize l x (fun j => (G j).windows.length) →
      (∃ cₕ : ℝ, 0 < cₕ ∧ ∀ᶠ j in l, L (x j) ^ bStar / 2 ≤ (G j).T ∧
        (G j).T ≤ L (x j) ^ B ∧ cₕ * L (x j) ^ (10 * B + 2) ≤ (G j).windows.length) →
    ∀ (Q₀ K : ℝ) (d₀ : ι → ℝ), 0 < Q₀ →
      (∀ᶠ j in l,
        let R := spectralEnvelope Q₀ (x j)
        GridDSpec.ControlledModel (X j) (G j).lattice (G j).basis (H j) ∧
        H j ≤ R ∧ (G j).diameter ≤ R ∧ ((G j).J₀ : ℝ) ≤ R ∧
        graphScale (G j) / R ≤ (Fintype.card (V j) : ℝ) ∧
        (Fintype.card (V j) : ℝ) ≤ K * graphScale (G j) ∧
        R⁻¹ ≤ d₀ j ∧ d₀ j ≤ density (G j) Finset.univ) →
      IndexedLift l x D delta0 G

end OrdinaryV89.SpectralLiftSpec
