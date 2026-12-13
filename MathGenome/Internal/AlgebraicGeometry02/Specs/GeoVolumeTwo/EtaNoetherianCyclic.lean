import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaDvrCover
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaHigherCover

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.EtaTorsor
open scoped AlgebraicGeometry
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.EtaNoetherianCyclic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def extension : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of A)) [SmoothOfRelativeDimension 1 f]
    [GeometricallyConnected f] [QuasiCompact f] [IsSeparated f]
    (σ : Spec (.of A) ⟶ X) (_ : σ ≫ f = 𝟙 _)
    (m : ℕ) (_ : IsUnit (m : A)) (ζ : A) (_ : IsPrimitiveRoot ζ m),
    let i := Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))
    let j := pullback.fst f i
    ∀ (Y : (pullback f i).Etale)
      (r : ULift.{u} (Multiplicative (ZMod m)) → (Y ⟶ Y)), SchemeTorsor Y r →
      ∀ (t : Spec (.of (FractionRing A)) ⟶ Y.left),
      t ≫ Y.hom ≫ j = i ≫ σ → t ≫ Y.hom ≫ pullback.snd f i = 𝟙 _ →
      ∃ (Z : X.Etale) (s : ULift.{u} (Multiplicative (ZMod m)) → (Z ⟶ Z)),
        SchemeTorsor Z s ∧ ∃ a : Y.left ⟶ Z.left,
          IsPullback Y.hom a j Z.hom ∧ ∀ g, (r g).left ≫ a = a ≫ (s g).left

end Specs.GeoVolumeTwo.EtaNoetherianCyclic
