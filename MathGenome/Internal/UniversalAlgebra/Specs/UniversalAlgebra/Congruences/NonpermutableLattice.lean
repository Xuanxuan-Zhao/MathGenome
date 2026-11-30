import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.Majority
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Kernels
import Mathlib.Data.Fintype.Fin

namespace UniversalAlgebra.NonpermutableLatticeSpec

open MajoritySpec

/-- Both chains have the lattice operations `max` and `min` of their natural order. -/
abbrev CollapseHom := Hom (latticeAlgebraValue (Fin 3)) (latticeAlgebraValue (Fin 2))

abbrev CollapseCongruence := Congruence (latticeAlgebraValue (Fin 3))

private def homOfMonotone (f : Fin 3 → Fin 2) (hf : Monotone f) : CollapseHom where
  toFun := f
  map_op' σ v := by
    change LatticeSymbol at σ
    cases σ
    · exact hf.map_sup (v (0 : Fin 2)) (v (1 : Fin 2))
    · exact hf.map_inf (v (0 : Fin 2)) (v (1 : Fin 2))

/-- The quotient identifying 0 and 1. -/
def lowerCollapseValue : CollapseHom :=
  homOfMonotone ![0, 0, 1] (by
    change ∀ x y : Fin 3, x ≤ y → (![0, 0, 1] : Fin 3 → Fin 2) x ≤ ![0, 0, 1] y
    decide)

/-- The quotient identifying 1 and 2. -/
def upperCollapseValue : CollapseHom :=
  homOfMonotone ![0, 1, 1] (by
    change ∀ x y : Fin 3, x ≤ y → (![0, 1, 1] : Fin 3 → Fin 2) x ≤ ![0, 1, 1] y
    decide)

def lowerCongruenceValue : CollapseCongruence := KernelSpec.kernelValue lowerCollapseValue

def upperCongruenceValue : CollapseCongruence := KernelSpec.kernelValue upperCollapseValue

def LowerCollapseMonotone : Prop := Monotone lowerCollapseValue.toFun

def UpperCollapseMonotone : Prop := Monotone upperCollapseValue.toFun

def LowerCollapseSurjective : Prop := Function.Surjective lowerCollapseValue.toFun

def UpperCollapseSurjective : Prop := Function.Surjective upperCollapseValue.toFun

/-- The two kernels give a pair in the forward composite with middle point 1. -/
def ForwardComposition : Prop :=
  lowerCongruenceValue.r 0 1 ∧ upperCongruenceValue.r 1 2 ∧
    Relation.Comp lowerCongruenceValue.r upperCongruenceValue.r 0 2

/-- The point 0 has only itself as an upper-kernel neighbor and 2 is outside its lower class. -/
def ReverseCompositionFails : Prop :=
  (∀ x : Fin 3, upperCongruenceValue.r 0 x → x = 0) ∧
    ¬ lowerCongruenceValue.r 0 2 ∧
    ¬ Relation.Comp upperCongruenceValue.r lowerCongruenceValue.r 0 2

def KernelsDoNotPermute : Prop :=
  ¬ TermConditionsSpec.permutesValue lowerCongruenceValue upperCongruenceValue

def ChainCongruenceDistributive : Prop :=
  TermConditionsSpec.algebraDistributiveValue (latticeAlgebraValue (Fin 3))

end UniversalAlgebra.NonpermutableLatticeSpec
