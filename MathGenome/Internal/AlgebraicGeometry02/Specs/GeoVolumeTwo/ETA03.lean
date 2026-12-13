import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaDerived
import Mathlib.AlgebraicGeometry.Morphisms.Finite

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
universe u
namespace Specs.GeoVolumeTwo.ETA03
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard

def finiteImages (A : Type (u+1)) [Category.{u} A] [Abelian A]
    [HasColimitsOfSize.{u,u} A] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)] : Prop :=
  ∀ (c : continuousChange.{u}) {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f],
    PreservesFiniteLimits (direct A c f) ∧ PreservesFiniteColimits (direct A c f) ∧
    (∀ (n : ℕ), 0 < n → ∀ F : Sh X A, IsZero ((Rq (A := A) c f n).obj F)) ∧
    ∀ (a : Adjoints A c) {W T : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ T}
      {g : T ⟶ S} (h : IsPullback p q f g), IsIso (baseChange (c := c) a h.w)

def groups : Prop := finiteImages AddCommGrpCat.{u}
def modules : Prop := ∀ (R : Type u) [CommRing R], finiteImages (ModuleCat.{u} R)
end Specs.GeoVolumeTwo.ETA03
