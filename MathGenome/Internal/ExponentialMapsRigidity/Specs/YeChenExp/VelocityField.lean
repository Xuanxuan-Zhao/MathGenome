import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.VelocityExtension
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WeakData
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia

open MeasureTheory Metric Set
open scoped ENNReal

namespace Specs.YeChenExp.VelocityField

open MotionQuotients

/-- The velocity of a conjugating periodic-point motion produces a nonzero
invariant weak derivative. Its unit-modulus normalization is a Julia line field. -/
def motionVelocity_lineField_type : Prop :=
  ∀ (a : ℂ) (r : ℝ) (c : ℂ) (h : ℂ → ℂ → ℂ),
    c ∈ ball a r → c ≠ 0 →
    (∀ n z, Exp.PeriodicPoint c n z → Exp.Repelling c n z) →
    IsPeriodicMotion (ball a r) c h →
    (∀ s ∈ ball a r, ∀ z ∈ periodicLocus c, h s (Exp.f c z) = Exp.f s (h s z)) →
    ∃ V ν : ℂ → ℂ,
      Continuous V ∧ EqOn V (motionVelocity h c) (periodicLocus c) ∧
      (∀ z, V (Exp.f c z) = deriv (Exp.f c) z * V z + Complex.exp z) ∧
      MemLp ν ∞ Base.planeArea ∧ WeakData.HasWeakDbarOn univ V ν ∧
      Field.InvariantCoefficient (Exp.f c) ν ∧ (¬ ν =ᵐ[Base.planeArea] 0) ∧
      Field.InvariantLineFieldOn (Exp.f c) (Julia.J c) (fun z => ν z / (‖ν z‖ : ℂ))

end Specs.YeChenExp.VelocityField
