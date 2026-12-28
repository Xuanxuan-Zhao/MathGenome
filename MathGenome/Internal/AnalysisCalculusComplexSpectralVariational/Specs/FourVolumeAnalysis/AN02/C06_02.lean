import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C05.SecondOrderTests

open Set
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C02.DerivativeInterfaces.Model
open Specs.D04.C03.HigherInterfaces.Model
open Specs.D04.C03.Symmetry.Model
open Specs.D04.C05.ExtremaInterfaces.Model

namespace Specs.FourVolumeAnalysis.AN02

def secondOrder_minimum : Prop := Specs.D04.C05.SecondOrderTests.secondOrder_minimumType

def secondOrder_maximum : Prop := Specs.D04.C05.SecondOrderTests.secondOrder_maximumType

def secondOrder_positive : Prop := Specs.D04.C05.SecondOrderTests.secondOrder_positiveType

def secondOrder_negative : Prop := Specs.D04.C05.SecondOrderTests.secondOrder_negativeType

def secondOrder_indefinite : Prop := Specs.D04.C05.SecondOrderTests.secondOrder_indefiniteType

def secondOrder_dimension_zero : Prop := Specs.D04.C05.SecondOrderTests.secondOrder_dimension_zeroType

def zeroHessian_coordinate_examples : Prop :=
  ∀ (n : ℕ) (i : Fin n),
    let f : E n → ℝ := fun x => (x i)^4
    let g : E n → ℝ := fun x => -(x i)^4
    let k : E n → ℝ := fun x => (x i)^3
    TimesDifferentiableAt 2 univ f 0 ∧ TimesDifferentiableAt 2 univ g 0 ∧
    TimesDifferentiableAt 2 univ k 0 ∧
    totalDerivative f 0 = 0 ∧ totalDerivative g 0 = 0 ∧ totalDerivative k 0 = 0 ∧
    hessian f 0 = 0 ∧ hessian g 0 = 0 ∧ hessian k 0 = 0 ∧
    LocalMinimumOn univ f 0 ∧ ¬ LocalMaximumOn univ f 0 ∧
    LocalMaximumOn univ g 0 ∧ ¬ LocalMinimumOn univ g 0 ∧ SaddlePoint univ k 0

end Specs.FourVolumeAnalysis.AN02
