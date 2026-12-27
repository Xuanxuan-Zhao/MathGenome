import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.UniformGrid

open Filter MeasureTheory MeasurableSpace
namespace JointAnalysis.Loeb.Grid
noncomputable section
variable {U : Ultrafilter ℕ}

/-- The spike, extended by zero outside the grid. -/
def spike (N : StarNat U) : InternalFun U ℕ ℝ :=
  Germ.map (fun n j : ℕ => if j = 1 then (n : ℝ) else 0) N

namespace Expected
def loss : Prop := ∀ {U : Ultrafilter ℕ} (N : StarNat U), IsFree U → InfiniteSize N →
  evalFun (spike N) 1 = toReal N ∧
  (∀ j : StarNat U, j ≠ 1 → evalFun (spike N) j = 0) ∧
  absMass (H N) (weight N) (spike N) = 1 ∧
  hfSum (H N) (weight N * spike N) = 1 ∧
  st (hfSum (H N) (weight N * spike N)) = 1 ∧
  (∀ m : ℕ, tailMass (H N) (weight N) (spike N) m = 1 ∧
    st (tailMass (H N) (weight N) (spike N) m) = 1) ∧
  ¬ SIntegrable (H N) (weight N) (spike N) ∧
  ∃ M : InternalMass U (H N), M.family = subFamily (H N) ∧
    (∀ A, evalFun M.map A = hfSum A (weight N)) ∧
    ∃ ν : @Measure (realize (H N)) (generateFrom M.algebra),
      (∀ A ∈ M.algebra, ν A = M.cost A) ∧ ν.completion Set.univ = 1 ∧
      ν.completion {j | j.val = 1} = 0 ∧
      ∀ᵐ j ∂ν.completion, IsFiniteReal (evalFun (spike N) j.val) ∧
        st (evalFun (spike N) j.val) = 0
end Expected
end
end JointAnalysis.Loeb.Grid
