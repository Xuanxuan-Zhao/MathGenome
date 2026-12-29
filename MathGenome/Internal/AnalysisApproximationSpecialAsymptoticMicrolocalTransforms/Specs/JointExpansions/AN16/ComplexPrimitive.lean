import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Complex.Basic

open MeasureTheory Set
namespace Specs.JointExpansions.AN16

def complexPrimitive : Prop :=
  ∀ {f : ℝ → ℂ} {a b c : ℝ}, IntervalIntegrable f volume a b → c ∈ uIcc a b →
    AbsolutelyContinuousOnInterval (fun x => ∫ t in c..x, f t) a b ∧
    ContinuousOn (fun x => ∫ t in c..x, f t) (uIcc a b) ∧
    ∀ᵐ x ∂volume.restrict (uIcc a b), HasDerivAt (fun y => ∫ t in c..y, f t) (f x) x

def complexFTC : Prop :=
  ∀ {F : ℝ → ℂ} {a b : ℝ}, AbsolutelyContinuousOnInterval F a b →
    IntervalIntegrable (deriv F) volume a b ∧
    (∀ᵐ x ∂volume.restrict (uIcc a b), HasDerivAt F (deriv F x) x) ∧
    (∫ t in a..b, deriv F t) = F b - F a

def complexIntegrationByParts : Prop :=
  ∀ {F G f g : ℝ → ℂ} {a b : ℝ},
    AbsolutelyContinuousOnInterval F a b → AbsolutelyContinuousOnInterval G a b →
    (∀ᵐ x ∂volume.restrict (uIcc a b), HasDerivAt F (f x) x) →
    (∀ᵐ x ∂volume.restrict (uIcc a b), HasDerivAt G (g x) x) →
    (∫ t in a..b, G t * f t) = G b * F b - G a * F a - ∫ t in a..b, g t * F t

end Specs.JointExpansions.AN16
