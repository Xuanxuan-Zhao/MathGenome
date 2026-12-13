import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA08
import Mathlib.FieldTheory.PurelyInseparable.Basic

open CategoryTheory AlgebraicGeometry GeoVolumeTwo GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Slice GeoVolumeTwo.Continuity
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.EtaInseparable
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard

/-- Restriction on cohomology is induced by the adjunction unit and the
canonical identification of the base change of the terminal object. -/
def invariance : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [IsPurelyInseparable k K]
    (X : SchemeOverRing k) [CompactSpace X.left] [QuasiSeparatedSpace X.left]
    (d : continuousChange.{u}) (a : Adjoints AddCommGrpCat.{u} d)
    (P : Pull AddCommGrpCat.{u} d) (F : Sh X.left AddCommGrpCat.{u}) (n : ℕ),
    let f := projection X (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    IsIso (along P ((a f).unit.app F) (identityObject X.left) (overIdentity f).inv n)

end Specs.GeoVolumeTwo.EtaInseparable
