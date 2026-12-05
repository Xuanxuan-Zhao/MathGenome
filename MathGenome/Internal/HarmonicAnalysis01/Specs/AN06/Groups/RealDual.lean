import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.CharacterData
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! The compact-open character group of the additive real line. -/

namespace Specs.AN06.Groups

def realCharacterType :=
  Multiplicative ℝ →* PontryaginDual (Multiplicative ℝ)

/-- The parameter `t` gives the character `x ↦ exp(2πixt)`. -/
noncomputable def realCharacter : Multiplicative ℝ →* PontryaginDual (Multiplicative ℝ) where
  toFun t :=
    { toFun := fun x => Circle.exp (2 * Real.pi * x.toAdd * t.toAdd)
      map_one' := by simp
      map_mul' := by
        intro x y
        change Circle.exp (2 * Real.pi * (x.toAdd + y.toAdd) * t.toAdd) = _
        rw [show 2 * Real.pi * (x.toAdd + y.toAdd) * t.toAdd =
          2 * Real.pi * x.toAdd * t.toAdd + 2 * Real.pi * y.toAdd * t.toAdd by ring,
          Circle.exp_add]
      continuous_toFun := Circle.exp.continuous.comp (by
        change Continuous (fun x : ℝ => 2 * Real.pi * x * t.toAdd)
        fun_prop) }
  map_one' := PontryaginDual.ext fun x => by
    change Circle.exp (2 * Real.pi * x.toAdd * 0) = 1
    simp
  map_mul' s t := PontryaginDual.ext fun x => by
    change Circle.exp (2 * Real.pi * x.toAdd * (s.toAdd + t.toAdd)) =
      Circle.exp (2 * Real.pi * x.toAdd * s.toAdd) *
        Circle.exp (2 * Real.pi * x.toAdd * t.toAdd)
    rw [mul_add, Circle.exp_add]

def realCharacterIsHomeomorphProp : Prop :=
  IsHomeomorph (realCharacter : Multiplicative ℝ → PontryaginDual (Multiplicative ℝ))

end Specs.AN06.Groups
