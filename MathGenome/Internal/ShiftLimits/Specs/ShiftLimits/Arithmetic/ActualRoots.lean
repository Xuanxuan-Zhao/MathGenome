import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.JointPower
import Mathlib.Probability.Kernel.CondDistrib

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace ShiftLimits.ActualRootsSpec

open ProcessSpec LiftingSpec PowerDataSpec JointPowerSpec

noncomputable section

/-- On an observed pair of paths, apply the root kernel to their sitewise products. -/
def actualRootKernel (r : ℕ+) : Kernel (Path Circle × Path Circle) (Path Circle) :=
  (rootProcessKernel r).comap (fun p h => p.1 h * p.2 h)
    (measurable_pi_iff.mpr fun h =>
      ((measurable_pi_apply h).comp measurable_fst).mul
        ((measurable_pi_apply h).comp measurable_snd))

instance (r : ℕ+) : IsMarkovKernel (actualRootKernel r) := by
  unfold actualRootKernel
  infer_instance

abbrev actualRootKernelType := type_of% actualRootKernel

/-- The factors enumerate the distinct roots of the product at each site. -/
def actualRootKernelProductStatement : Prop :=
  ∀ (r : ℕ+) (p : Path Circle × Path Circle),
    actualRootKernel r p =
      Measure.infinitePi fun h : ℤ =>
        ((r : ℕ) : ℝ≥0∞)⁻¹ • ∑ j : Fin (r : ℕ),
          Measure.dirac (rootSection r (p.1 h * p.2 h) * rootOfUnity r j)

/-- Equality of the conditional measures holds on a common conull set of observations. -/
def actualRootsStatement : Prop :=
  ∀ (α : ℝ), ArcSpec.IsArcLength α →
    ∀ {f : Phase} {N : ℕ → ℕ+}, Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∀ (d : PositivePowerData f N) (s : ℕ → ℕ), StrictMono s →
    ∀ (L : JointLaw (fun _ : Fin 3 => Circle)),
    IsShiftLimitAlong (fun j => jointPath (powerRows d (s j)))
      (selectedCutoffs (.positive d) ∘ s) L →
    (∀ m, ArithmeticEntropyBound α (.positive d) m) →
    let μ := (L : Measure (JointPath (fun _ : Fin 3 => Circle)))
    let obs := fun x : JointPath (fun _ : Fin 3 => Circle) =>
      (componentPath 1 x, componentPath 2 x)
    condDistrib (componentPath 0) obs μ =ᵐ[μ.map obs] actualRootKernel d.power

end

end ShiftLimits.ActualRootsSpec
