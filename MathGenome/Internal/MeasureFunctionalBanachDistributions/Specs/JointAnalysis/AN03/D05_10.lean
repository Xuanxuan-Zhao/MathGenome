import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.GridLaw
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D05_08
import Mathlib.Topology.Order.ProjIcc

open Filter MeasureTheory MeasurableSpace JointAnalysis.Loeb JointAnalysis.Loeb.Grid
open scoped unitInterval
noncomputable section

/-- Coordinatewise *h(j/N). Projection only extends the function outside
the finite grid, since 1 ≤ j ≤ n implies j/n ∈ [0,1]. -/
def JointAnalysis.Loeb.Grid.samples {U : Ultrafilter ℕ} (N : StarNat U) (h : I → ℝ) :
    InternalFun U ℕ ℝ :=
  Germ.map (fun n : ℕ => fun j : ℕ =>
    h (Set.projIcc 0 1 zero_le_one ((j : ℝ) / (n : ℝ)))) N

namespace Specs.JointAnalysis.AN03.D05_10
open UnitVolume

def gridIntegration : Prop :=
  ∀ {U : Ultrafilter ℕ} (N : StarNat U), IsFree U → InfiniteSize N →
    ∀ M : InternalMass U (H N), M.family = subFamily (H N) →
    (∀ A ∈ realize M.family, evalFun M.map A = hfSum A (weight N)) →
    ∀ ν : @Measure (realize (H N)) (generateFrom M.algebra),
    (∀ E ∈ M.algebra, ν E = M.cost E) →
    letI : MeasurableSpace (realize (H N)) :=
      eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)
    ∃ f : realize (H N) → CompletedValue, (∀ j, ((show I from f j) : ℝ) = T N j) ∧
      MeasurePreserving f ν.completion lebesgueVolumeValue ∧
      (∀ h : I → ℝ, Continuous h →
        IsFiniteReal (1 / toReal N * hfSum (H N) (samples N h)) ∧
        st (1 / toReal N * hfSum (H N) (samples N h)) =
          ∫ t : CompletedValue, h t ∂lebesgueVolumeValue) ∧
      (∀ h : CompletedValue → ℝ, Integrable h lebesgueVolumeValue →
        Integrable (h ∘ f) ν.completion ∧
        ∃ F : InternalFun U ℕ ℝ, SIntegrable (H N) (weight N) F ∧
          (∀ᵐ j ∂ν.completion, IsFiniteReal (evalFun F j.val) ∧
            st (evalFun F j.val) = h (f j)) ∧
          st (hfSum (H N) (weight N * F)) = ∫ t, h t ∂lebesgueVolumeValue)

end Specs.JointAnalysis.AN03.D05_10
