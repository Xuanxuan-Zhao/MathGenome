import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DesDiagonal
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DesTorsors

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped CategoryTheory.Obj MonObj GrpObj
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.DES03
open _root_.GeoVolumeTwo.Stacks
variable {S : Scheme.{u}} {G X T V : Over S} [GrpObj G] [ModObj G X]

abbrev AtlasPoint (y : Object G X T) (V : Over S) :=
  DiagPoint (trivialAtlas G X) y V

def identityImage {y : Object G X T} (a : AtlasPoint y V) : V ⟶ y.data.P :=
  (forgetPoint a).app (𝟙 V) (lift a.l (1 : V ⟶ G)) (by
    change lift a.l (1 : V ⟶ G) ≫ fst X G = 𝟙 V ≫ a.l ≫ 𝟙 X
    simp)

/-- The universal point represents the two-fibre product on the actual
pullback bundle. The two projections and identity evaluation are specified
on every generalized point. -/
def atlasPullback : Prop :=
  ∀ {S : Scheme.{u}} (G X : Over S) [GrpObj G] [ModObj G X]
    [Smooth G.hom] [IsAffineHom G.hom] [IsSeparated X.hom]
    (T : Over S) (y : Object G X T),
    ∃ d : AtlasPoint y y.scheme.left, d.r = y.scheme.hom ∧
      ∀ V : Over S, Function.Bijective (fun k : V ⟶ y.scheme.left => d.pre k) ∧
        ∀ k : V ⟶ y.scheme.left,
          identityImage (d.pre k) = k ≫ pullback.snd y.along y.data.π ∧
          (d.pre k).l = k ≫ pullback.snd y.along y.data.π ≫ y.data.uMap

def conclusion (G X : Over S) [GrpObj G] [ModObj G X] : Prop :=
  (quotientSystem G X).Algebraic ∧
  (quotientSystem G X).Atlas (trivialAtlas G X) @Smooth ∧
  (IsFinite G.hom → Etale G.hom →
    (quotientSystem G X).Atlas (trivialAtlas G X) @Etale ∧ (quotientSystem G X).DM)

def quotient : Prop :=
  ∀ {S : Scheme.{u}} (G X : Over S) [GrpObj G] [ModObj G X]
    [Smooth G.hom] [IsAffineHom G.hom] [IsSeparated X.hom], conclusion G X

def classifying : Prop :=
  ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G] [Smooth G.hom] [IsAffineHom G.hom],
    ∃ _ : ModObj G (Over.mk (𝟙 S)), conclusion G (Over.mk (𝟙 S))
end Specs.GeoVolumeTwo.DES03
