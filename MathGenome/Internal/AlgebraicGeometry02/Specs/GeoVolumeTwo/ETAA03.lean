import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaKummer
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSlice
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Curves

open AlgebraicGeometry CategoryTheory Limits
open GeoVolumeTwo GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.ETAA03
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

abbrev coeff (X : Scheme.{u}) (d : ℕ) :=
  (constantAb X).obj (AddCommGrpCat.of (cyclicCoefficients X d))

/-- Send each constant section to the same constant on the base change. -/
def constantMap (c : continuousChange.{u}) {X Y : Scheme.{u}} (f : X ⟶ Y) (d : ℕ) :
    coeff Y d ⟶ (direct AddCommGrpCat c f).obj (coeff X d) where
  hom := sheafifyLift Y.smallEtaleTopology
    (show cyclicPre Y d ⟶ ((direct AddCommGrpCat c f).obj (coeff X d)).obj from
      Functor.whiskerLeft (change f).op (toSheafify X.smallEtaleTopology (cyclicPre X d)))
    ((direct AddCommGrpCat c f).obj (coeff X d)).property

def affineCurve : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (U : SchemeOverRing k)
    [IsAffine U.left], IsSmoothCurve U.hom → ∀ d : ℕ, 1 ≤ d → IsUnit (d : k) →
    (∀ q : ℕ, 1 < q → IsZero ((H AddCommGrpCat.{u} U.left q).obj (coeff U.left d))) ∧
    ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K],
      let f := GeoVolumeTwo.projection U (Spec.map (CommRingCat.ofHom (algebraMap k K)))
      ∀ (c : continuousChange.{u}) (s : Derived.System AddCommGrpCat.{u} c),
      ∃ hf : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c f)),
        ∀ q : ℕ, IsIso (Slice.pullCohomology s f hf
          (((s.adj f).homEquiv _ _).symm (constantMap c f d)) q)
end Specs.GeoVolumeTwo.ETAA03
