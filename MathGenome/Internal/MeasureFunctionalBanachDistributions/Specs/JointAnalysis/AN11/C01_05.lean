import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C02_01
noncomputable section
open P102.U4 TopologicalSpace
namespace JointAnalysis.AN11.LocalStructure

/-- The formally self-transpose operator 1 - Δ on compact tests. -/
def testOp {d : ℕ} (V : Opens (Space d)) : TestSpace ℂ V →L[ℂ] TestSpace ℂ V :=
  ContinuousLinearMap.id ℂ _ - ∑ i : Fin d, testPartialWord V [i,i]

def step {d : ℕ} {V : Opens (Space d)} (T : DistributionSpace ℂ V) :
    DistributionSpace ℂ V := T.comp (testOp V)

/-- The span records a finite linear combination of distributional derivatives
of the same continuous function, with the order-zero term allowed. -/
def statement : Prop :=
  ∀ {d : ℕ} (U V : Opens (Space d)) (u : DistributionSpace ℂ U)
    (_ : IsCompact (closure (V : Set (Space d)))) (h : closure (V : Set (Space d)) ⊆ U),
    ∃ (g : Space d → ℂ) (k : ℕ), Continuous g ∧ (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) ∧
      restrictDistribution (show V ≤ U from Set.Subset.trans subset_closure h) u =
        step^[k] (regularDistribution V g) ∧
      restrictDistribution (show V ≤ U from Set.Subset.trans subset_closure h) u ∈
        Submodule.span ℂ (Set.range fun α : MultiIndex d =>
          distributionPartial α (regularDistribution V g))
end JointAnalysis.AN11.LocalStructure
