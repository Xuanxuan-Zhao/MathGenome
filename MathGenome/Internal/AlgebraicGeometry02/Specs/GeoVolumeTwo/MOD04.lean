import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicJac
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.AbelLines

open AlgebraicGeometry CategoryTheory
open GeoVolumeTwo GeoVolumeTwo.Rigid
open Specs.GeoVolumeTwo.PicOpen (Hyp)
open Specs.GeoVolumeTwo.PicCurve Specs.GeoVolumeTwo.PicJac
open Specs.GeoVolumeTwo.AbelLines Specs.GeoVolumeTwo.ProjBundle
open SchemeFoundations.LineBundles (dualIsLineBundle)
open scoped CategoryTheory.Obj CategoryTheory.MonObj

universe u
noncomputable section
namespace Specs.GeoVolumeTwo.MOD04
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Over the degree stratum, the structural arrow of each test classifies
the rigidified divisor twist. Identifies gives the natural equivalence
with the functor of lines and its evaluation equation. -/
def ProjectiveDescription {k : Type u} [Field k] {X P S : SchemeOverRing k}
    {e : Over.mk (𝟙 _) ⟶ X} (R : Representation e P)
    (h : LineMaps.cartier.{u}) (d : ℕ) (i : S ⟶ P) : Prop :=
  let A := pullPair i R.universal
  IsLocallyFreeOfRank (V A) (d + 1 - genus X.hom) ∧
  (∀ {T : SchemeOverRing k} (f : T ⟶ S), IsIso (comparison A f)) ∧
  Nonempty (Model (dual (V A))) ∧
  (∀ M : Model (dual (V A)), Identifies h A d M) ∧
  (∀ (Q : Over S.left) (D : Fibre h A d Q),
    R.classify _ (arrow (S := S) Q ≫ i) =
      lineClass e _ (Divisor.twist X h dualIsLineBundle D.val)) ∧
  (d = 0 → ∀ (Q : Over S.left) (D : Fibre h A d Q), D.val.val = ⊤)

def rigidifiedPicard : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : SchemeOverRing k}, Hyp X →
    ∀ (e : Over.mk (𝟙 _) ⟶ X),
    ∃ (P : SchemeOverRing k) (_ : GrpObj P) (R : Representation e P),
      (∀ (T : SchemeOverRing k) (f g : T ⟶ P),
        R.classify T (f * g) = product (R.classify T f) (R.classify T g)) ∧
      (∀ (T : SchemeOverRing k) (f : T ⟶ P),
        R.classify T f = classOfPair (pullPair f R.universal)) ∧
      IsSeparated P.hom ∧ Strata R ∧
      (∃ (J : SchemeOverRing k) (_ : GrpObj J) (j : J ⟶ P),
        IsMonHom j ∧ Stratum R 0 j ∧ ConnectedSpace J.left ∧
        (∀ x, Set.range j.left = connectedComponent ((groupUnit P).left x)) ∧
        IsAbelianVariety J ∧ schemeDimension J.left = genus X.hom) ∧
      ∃ h : LineMaps.cartier.{u}, ∀ (d : ℕ), Large X d →
        ∀ (S : SchemeOverRing k) (i : S ⟶ P), Stratum R d i →
          ProjectiveDescription R h d i

end Specs.GeoVolumeTwo.MOD04
