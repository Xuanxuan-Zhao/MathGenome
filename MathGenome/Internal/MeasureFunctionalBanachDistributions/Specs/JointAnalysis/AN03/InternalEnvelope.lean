import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.InternalMass
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

open scoped ENNReal
namespace JointAnalysis.Loeb.Expected
open InternalMass
universe u

/-- The strict comparison encodes both finiteness of the sum and positive slack. -/
def internalEnvelope : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : Type u} [Nonempty S] {Ω : InternalSet U S}
    (M : InternalMass U Ω), IsFree U →
    ∀ (A : ℕ → Set (realize Ω)), (∀ j, A j ∈ M.algebra) →
    ∀ t : ℝ, (∑' j, M.cost (A j)) < ENNReal.ofReal t →
    ∃ B ∈ realize M.family, (⋃ j, A j) ⊆ trace Ω B ∧
      evalFun M.map B < standard U t ∧ M.cost (trace Ω B) ≤ ENNReal.ofReal t

end JointAnalysis.Loeb.Expected
