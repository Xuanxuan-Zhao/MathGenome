import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.OpeningExample
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.GaussianLaw

open Filter

namespace ArithmeticShiftLaws.OpeningExample

open OpeningExampleSpec

theorem convergence : convergenceStatement :=
  ArithmeticShiftLaws.openingGaussianConvergence

theorem convergenceAlong : convergenceAlongStatement := by
  intro N hN
  have hpred : Tendsto (fun j => (N j).val - 1) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun k => eventually_atTop.mp ?_
    filter_upwards [hN.eventually_ge_atTop (k + 1)] with j hj
    omega
  apply (convergence.comp hpred).congr'
  refine Eventually.of_forall fun j => ?_
  have hcutoff : (⟨(N j).val - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = N j :=
    Subtype.ext (Nat.sub_add_cancel (N j).pos)
  simp only [Function.comp_apply, hcutoff]

end ArithmeticShiftLaws.OpeningExample
