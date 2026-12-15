import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Flow

open Filter
open LocalUniformity FlowSpec SpInvariantSpec SpKernelSpec

namespace OrdinaryV89.SpectralRootSpec

/-- Common root flow for the transferred dilation identities at the adopted width. -/
def rootFlowStatement.{a,u,v} : Prop :=
  ∀ (D d k m H : ℕ) (b : ℕ → ℕ),
    1 ≤ D → d ≤ D →
    Monotone b → 1 ≤ b 0 →
    ∃ Cgroup Cvector : ℕ, ∃ Cleft : ℕ → ℕ,
    ∀ Cg : ℝ, 1 ≤ Cg →
    ∀ {ι : Type a} (l : Filter ι) (R : RootData.{a,u,v} ι)
      (E : (i : ι) → SpGapsSpec.Record (R.vertices i) → ℝ → (R.group i).G)
      (η : (i : ι) → SpGapsSpec.Record (R.vertices i) → (R.group i).G),
      R.dimension = d → R.filtrationDegree = k →
      Tendsto R.scale l atTop →
      SpScaleSpec.GramRequirement l D OrdinaryV89.delta0 (logScale R) R.primeScale →
      (∀ᶠ i in l,
        SpGapsSpec.IsRetainedList Cg (R.scale i) (R.primeScale i) (R.radius i)
          (R.positions i) (R.records i) ∧
        R.scale i / Cg ≤ R.root i ∧ R.root i ≤ Cg * R.scale i ∧
        (logScale R i)⁻¹ * (R.vertices i : ℝ) * (SpGapsSpec.primeCount (R.primeScale i) : ℝ)^2
          ≤ ((R.records i).card : ℝ)) →
      LogPolynomialWith l R m H R.trajectory →
      ControlledWith l R b (fun i (e : ↥(R.records i)) => E i e) →
      (∀ᶠ i in l,
        (R.basis i).structureConstantsHeightAtMost (logScale R i ^ b 0) ∧
        ‖ChartSpec.logCoords (R.basis i).basis (R.trajectory i (R.root i))‖ ≤ logScale R i ^ b 0) →
      (∀ᶠ i in l, ∀ e ∈ R.records i, η i e ∈ (R.model i).lattice ∧
        ∀ t, R.trajectory i (dilation R i 0 1 e * t) = E i e t * R.trajectory i t * η i e) →
      RootFlow l R Cgroup Cvector Cleft

end OrdinaryV89.SpectralRootSpec
