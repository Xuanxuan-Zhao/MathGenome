import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.FranciaCharts
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BirDivisors

open AlgebraicGeometry CategoryTheory
open GeoVolumeTwo GeoVolumeTwo.Birational
open SchemeFoundations.DivisorSpecs (functionFieldPullback)
open Specs.GeoVolumeTwo.FranciaGrading Specs.GeoVolumeTwo.FranciaCharts
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.FranciaCanonical

/-- A common rational volume form, with both signs taken in the respective
nonnegative gradings. CartierMultiple tests every height-one point, so on
the normal model the invertible sheaf gives the divisorial extension even
at the isolated quotient point. Twist specifies the section transition ratios. -/
def result : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    let Z := Spec (CommRingCat.of (A k))
    ∃ (_ : IsIntegral Z) (a : Z.functionField) (t : Fin 3 → Z.functionField),
      ∀ (neg : Bool) (S : Side k neg) (e : S.gr 0 ≃+* A k),
        (∀ f, (e f : R k) = (f.val : R k)) →
        let X := Proj S.gr
        let p := contraction S e
        ∃ (_ : IsIntegral X) (_ : IsLocallyNoetherian X) (_ : IsDominant p)
          (D : QDiv X) (C : CartierDiv X),
          FormDivisor (p ≫ baseMap k) 3 (functionFieldPullback p a)
            (fun j => functionFieldPullback p (t j)) D ∧
          CartierMultiple (if neg then -D else D) 2 C ∧
          ∃ h, Veronese.Twist S.gr 2 ⟨associatedModule C, h⟩ ∧
            IsRelativelyAmple p ⟨associatedModule C, h⟩

end Specs.GeoVolumeTwo.FranciaCanonical
