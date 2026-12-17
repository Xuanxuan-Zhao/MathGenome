import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointErgodic
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FiniteInvariant
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LatticeLift

open Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.JointInvariantsSpec

open JointModelSpec JointErgodicSpec
open ErgodicComponents.Specs (GeneratesInvariant componentDistributionValue)
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)
local notation "Path" => ShiftSpec.Path
local notation "Torus" => NoiseSpec.Torus

/-- The leading vector of the original joint phase sampler is observable already
from its projected word. The full lifted word reads it through the basis map. -/
def observableTopsStatement : Prop :=
  ∀ {s b l : ℕ} (a : JointModelData s b l), IsAdmissibleJointModel a →
    ∃ g : Path (Torus (b + l)) → Torus (b + l), Measurable g ∧
      ∀ᵐ x ∂(jointModelInputLaw a : Measure (JointModelSample a)),
        g (jointProjectedSample a x).2.2 = inputTops a x

/-- The observed leading vector generates the completed invariant field of the
lifted law, including in rank zero and in degree zero. -/
def invariantDescriptionStatement : Prop :=
  ∀ {s b l : ℕ} (a : JointModelData s b l), IsAdmissibleJointModel a →
    let μ : Measure (Path (Torus s)) := jointModelLaw a
    MeasurePreserving ShiftSpec.shift μ μ ∧
    ∃ g : Path (Torus (b + l)) → Torus (b + l), Measurable g ∧
      (∀ᵐ x ∂(jointModelInputLaw a : Measure (JointModelSample a)),
        g (jointProjectedSample a x).2.2 = inputTops a x) ∧
      let top := g ∘ LatticeLiftSpec.projectWord a.basis
      GeneratesInvariant μ ShiftSpec.shift top ∧ μ.map top = topLaw a ∧
      ((Ergodic ShiftSpec.shift μ) ↔ ∃ t, top =ᵐ[μ] Function.const _ t) ∧
      ((Ergodic ShiftSpec.shift μ) ↔ l = 0 ∧ ∀ i, a.t i = 0) ∧
      ∃ κ : Kernel (Torus (b + l)) (Path (Torus s)), IsMarkovKernel κ ∧
        Disintegrates μ top id κ ∧
        (∀ᵐ t ∂topLaw a, Ergodic ShiftSpec.shift (κ t)) ∧
        ((l = 0 ∧ ∀ i, a.t i = 0) →
          componentDistributionValue μ top κ = Measure.dirac μ) ∧
        (¬ (l = 0 ∧ ∀ i, a.t i = 0) →
          NullSingletonClass (componentDistributionValue μ top κ))

end ComplexShiftLimits.JointInvariantsSpec
