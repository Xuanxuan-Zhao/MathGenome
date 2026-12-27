import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C04_DISJOINT
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_PERTURB

open MeasureTheory Filter ExpandedFA.P1.EquivalentBases.Spec
open scoped ENNReal Topology

namespace JointAnalysis.AN08.Kadec

def smallType : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 < p → p ≠ ∞ →
    let μ := volume.restrict (Set.Icc (0 : ℝ) 1)
    ∀ f : ℕ → Lp ℝ p μ, (∀ i, ‖f i‖ = 1) →
      Tendsto (fun i => eLpNorm (f i) 2 μ) atTop (𝓝 0) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        EquivalentFamilies (𝕜 := ℝ)
          (fun i => lp.single (E := fun _ : ℕ => ℝ) p i 1) (f ∘ σ) ∧
        ∃ P : Lp ℝ p μ →L[ℝ] Lp ℝ p μ,
          P.comp P = P ∧ P.range = closedSpan (f ∘ σ)

end JointAnalysis.AN08.Kadec
