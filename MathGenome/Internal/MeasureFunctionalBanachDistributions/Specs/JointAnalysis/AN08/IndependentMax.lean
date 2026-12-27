import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Gaussian
import Mathlib.Probability.HasLaw

open MeasureTheory ProbabilityTheory
namespace JointAnalysis.AN08.Specs

def independentMax : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (hm : 2 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Fin m → Ω → ℝ), iIndepFun G P →
    (∀ i, HasLaw (G i) (gaussianReal 0 1) P) →
    c * Real.sqrt (Real.log ((m : ℝ) + 1)) ≤
      ∫ ω, Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i => G i ω) ∂P

end JointAnalysis.AN08.Specs
