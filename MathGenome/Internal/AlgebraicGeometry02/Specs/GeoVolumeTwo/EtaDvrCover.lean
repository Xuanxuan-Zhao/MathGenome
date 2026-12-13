import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaNormalCover
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Divisors
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.EtaTorsor
open scoped AlgebraicGeometry
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.EtaDvrCover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def regular : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of A)) [SmoothOfRelativeDimension 1 f]
    (x : X), IsRegularLocalRing (X.presheaf.stalk x) ∧ ringKrullDim (X.presheaf.stalk x) ≤ 2

def rootMap {R : CommRingCat.{u}} (m : ℕ) (v : R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot (Polynomial.X ^ m - Polynomial.C v))))

def equation {X T : Scheme.{u}} (p : T ⟶ X) [IsIntegral X] (m : ℕ)
    (h : X.functionField) : Prop :=
  ∃ a : Spec (.of (AdjoinRoot (Polynomial.X ^ m - Polynomial.C h))) ⟶ T,
    IsPullback (rootMap (R := X.functionField) m h) a
      (X.fromSpecStalk (genericPoint X)) p

def extension : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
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
      let p := Y.hom ≫ j
      ∃ (_ : QuasiCompact p) (_ : QuasiSeparated p) (_ : IsIntegral X) (_ : IsLocallyNoetherian X),
        Etale p.fromNormalization ∧
        (∃ h : X.functionField, h ≠ 0 ∧ equation p m h) ∧
        (∀ h : X.functionField, h ≠ 0 → equation p m h →
          (∀ x : X, Order.coheight x = 1 → (m : ℤ) ∣ Scheme.ord h x) ∧
          ∀ x : X, ∃ (v : (X.presheaf.stalk x)ˣ) (b : X.functionField),
            h = algebraMap (X.presheaf.stalk x) X.functionField v * b ^ m ∧
            ∃ a : Spec (.of (AdjoinRoot (Polynomial.X ^ m - Polynomial.C v.val))) ⟶
                p.normalization,
              IsPullback (rootMap (R := X.presheaf.stalk x) m v.val) a
                (X.fromSpecStalk x) p.fromNormalization)

end Specs.GeoVolumeTwo.EtaDvrCover
