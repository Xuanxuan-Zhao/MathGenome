import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Descent

open Filter LocalUniformity SpRecordsSpec SpScaleSpec

namespace OrdinaryV89.SpectralDescentSpec

/-- The common spectral family used in the transfer argument of the adopted paper.
The width is fixed at `delta0` before the structural exponents are chosen.
The retained trajectories and their grid corrections refer to the original windows. -/
def descentStatement.{a,u,v,w,z} : Prop :=
  ∀ (D kMax : ℕ), 1 ≤ D → 1 ≤ kMax →
    ∃ (bg : ℝ) (Ch Cgroup Cgrid Cvector Cleft : ℕ),
      IsGraphExponent D delta0 bg ∧ 0 < Ch ∧
      ∀ {ι : Type a} (l : Filter ι) (x : ι → ℝ) (bStar B : ℝ),
        Tendsto x l atTop → bg + 2 ≤ bStar → bStar < B →
      ∀ (shape : ι → Fin kMax × Fin (D + 1))
        {M : ι → NilpotentLieGroup.{u,v}}
        {X : ∀ j, FilteredNilmanifold (M j) ((shape j).1.val + 1)}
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
          SpExpandSpec.graphScale (G j) / R ≤ (Fintype.card (V j) : ℝ) ∧
          (Fintype.card (V j) : ℝ) ≤ K * SpExpandSpec.graphScale (G j) ∧
          R⁻¹ ≤ d₀ j ∧ d₀ j ≤ density (G j) Finset.univ) →
        ∃ Q Qsize : ℝ, 0 < Q ∧ 0 < Qsize ∧
          ((∀ᶠ j in l, ∀ a, ¬ GridDSpec.UnitGridObstruction (X j) (G j).basis
            ((G j).windows.trajectory a) (SpRelationSpec.window (G j).windows a)
            (spectralEnvelope Q (x j))) →
          ∀ᶠ j in l, DescentSpec.RetainedFlow (G j) Ch Cgroup Cgrid Cvector Cleft
            (spectralEnvelope Qsize (x j)))


end OrdinaryV89.SpectralDescentSpec
