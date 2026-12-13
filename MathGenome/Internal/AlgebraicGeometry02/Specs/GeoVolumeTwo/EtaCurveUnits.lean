import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaDivisor
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaDerived

open AlgebraicGeometry CategoryTheory Limits
open Specs.SchemeFoundations.IntegralSchemeNormalization
open GeoVolumeTwo GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Divisor GeoVolumeTwo.Etale.Derived
universe u
namespace Specs.GeoVolumeTwo.EtaCurveUnits
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

def vanishing : Prop :=
  ∀ (d : rootsDescent.{u}) (c : continuousChange.{u}) {k : Type u} [Field k]
    [IsAlgClosed k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) (h : IsIntegralCurve p) [Smooth p],
    letI := h.1
    (∀ n : ℕ, 0 < n →
      IsZero ((Rq (A := AddCommGrpCat.{u}) c (genericPointMorphism X) n).obj (Gm d _)) ∧
      IsZero ((H AddCommGrpCat.{u} X n).obj (rational d c X)) ∧
      IsZero ((H AddCommGrpCat.{u} X n).obj (divisors c X))) ∧
    ∀ q : ℕ, 2 ≤ q → IsZero ((H AddCommGrpCat.{u} X q).obj (Gm d X))
end Specs.GeoVolumeTwo.EtaCurveUnits
