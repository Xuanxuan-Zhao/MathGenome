import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETA03
import Mathlib.AlgebraicGeometry.Morphisms.Integral

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
universe u
namespace Specs.GeoVolumeTwo.EtaIntegral
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard

def clopens : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [IsIntegralHom f]
    {K : Type u} [Field K] [IsAlgClosed K] (s : Point S K),
    TopologicalSpace.IsTopologicalBasis {U : Set (show Scheme from pullback s f) | IsClopen U}

def images (A : Type (u+1)) [Category.{u} A] [Abelian A]
    [HasColimitsOfSize.{u,u} A] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)] : Prop :=
  ∀ (c : continuousChange.{u}) {X S : Scheme.{u}} (f : X ⟶ S) [IsIntegralHom f],
    PreservesFiniteLimits (direct A c f) ∧ PreservesFiniteColimits (direct A c f) ∧
    (∀ (n : ℕ), 0 < n → ∀ F : Sh X A, IsZero ((Rq (A := A) c f n).obj F)) ∧
    (∀ (a : Adjoints A c) {W T : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ T}
      {g : T ⟶ S} (h : IsPullback p q f g), IsIso (baseChange (c := c) a h.w)) ∧
    (∀ {K : Type u} [Field K] [IsAlgClosed K] (s : Point S K),
      Nonempty (direct A c f ⋙ (Scheme.pointSmallEtale s).sheafFiber ≅
        inverseImage A (pullback.snd s f) ⋙ sections A (pullback s f))) ∧
    (∀ F : Sh X A, IsZero ((direct A c f).obj F) → IsZero F) ∧
    (direct A c f).ReflectsIsomorphisms ∧
    (Surjective f → ∀ (a : Adjoints A c) (F : Sh S A), Mono ((a f).unit.app F))

def groups : Prop := images AddCommGrpCat.{u}
def modules : Prop := ∀ (R : Type u) [CommRing R], images (ModuleCat.{u} R)
end Specs.GeoVolumeTwo.EtaIntegral
