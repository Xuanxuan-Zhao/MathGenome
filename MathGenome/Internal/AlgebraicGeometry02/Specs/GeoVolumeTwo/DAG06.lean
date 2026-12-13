import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PerfectChange
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SheafDual

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry
open GeoVolumeTwo.SheafDual GeoVolumeTwo.ClosedCoinduction
open SchemeFoundations.DerivedSchemeSections (sections)
open Specs.SchemeFoundations.LocallyFreeDualTensorHom (tensorLeft)
open Specs.DerivedFormalization.CoinductionComplex (coinduceValue evaluationValue)
open Specs.DerivedFormalization.DerivedCoinduction (Coinduction evaluation)
open Specs.DerivedFormalization.DerivedRestriction (derivedRestrictScalarsValue)
universe u w z v
namespace Specs.GeoVolumeTwo.DAG06
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

/-- The general adjunction preserves each lower bound. Perfectness gives
evaluation and change of scalars, including the dg module action for a
nonflat change and the ordinary tensor ring in the flat case. -/
def rings : Prop :=
  coinductionType.{v,u,w} ∧ perfectEvaluationType.{u,w,v} ∧
  perfectComparisonType.{u,w,z,v} ∧ AlgebraChange.ordinaryDerivedChangeType.{u,w,z,v} ∧
  flatRegularChangeType.{u,w,z,v} ∧ flatPerfectMateType.{u,w,z,v}

/-- The same affine comparison identifies the counits on complexes and
after localization, for every choice of affine derived coinduction. -/
def affineCounit {Z X : Scheme.{u}} (i : Z ⟶ X) (H : X.Modules ⥤ Z.Modules)
    [H.Additive] (a : Scheme.Modules.pushforward i ⊣ H) : Prop :=
  ∀ U : X.Opens, IsAffineOpen U →
    let f := (i.app U).hom
    let S := (sections U).mapHomologicalComplex (.up ℤ)
    ∃ e : H.mapHomologicalComplex (.up ℤ) ⋙
        (sections (i ⁻¹ᵁ U)).mapHomologicalComplex (.up ℤ) ≅ S ⋙ coinduceValue.{u} f,
      ∀ I : CochainComplex X.Modules ℤ,
        (∀ (n : ℤ) (s : Γ(H.obj (I.X n), i ⁻¹ᵁ U)),
          (a.counit.app (I.X n)).app U s =
            (evaluationValue.{u} f (S.obj I)).f n ((e.hom.app I).f n s)) ∧
        (I.IsKInjective → ∀ G : Coinduction.{u} f,
          ∃ t : DerivedCategory.Q.obj ((H.mapHomologicalComplex (.up ℤ) ⋙
              (sections (i ⁻¹ᵁ U)).mapHomologicalComplex (.up ℤ)).obj I) ≅
              G.functor.obj (DerivedCategory.Q.obj (S.obj I)),
            (derivedRestrictScalarsValue f).map t.hom ≫
                G.adjunction.counit.app (DerivedCategory.Q.obj (S.obj I)) =
              (derivedRestrictScalarsValue f).map (DerivedCategory.Q.map (e.hom.app I)) ≫
                evaluation.{u} f (S.obj I))

/-- Duality on all complexes and its restriction to quasi-coherent cohomology.
The pullback and extraordinary inverse image are the two adjoints of the
same exact direct image. -/
def immersions : Prop :=
  ∀ {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (c : ℕ), regular i c →
  ∃ (_ : PreservesFiniteColimits (Scheme.Modules.pushforward i))
    (H : X.Modules ⥤ Z.Modules) (a : Scheme.Modules.pushforward i ⊣ H)
    (_ : H.Additive) (b : Comparison i H a)
    (R : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules)
    (d : (Scheme.Modules.pushforward i).mapDerivedCategory ⊣ R)
    (hp : mapsQc (Scheme.Modules.pushforward i).mapDerivedCategory) (hr : mapsQc R),
    computesHom i a d ∧ affineModels i H a b ∧ affineCounit i H a ∧
    Nonempty (onQc _ hp ⊣ onQc R hr) ∧ formula i c R ∧
    let T := tensorLeft (normalDet i c)
    ∃ (_ : T.Additive) (_ : PreservesFiniteLimits T) (_ : PreservesFiniteColimits T)
      (P : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules),
      Nonempty (P ⊣ (Scheme.Modules.pushforward i).mapDerivedCategory) ∧ mapsQc P ∧
      Nonempty (R ≅ P ⋙ T.mapDerivedCategory ⋙ shiftFunctor _ (-(c : ℤ)))

end Specs.GeoVolumeTwo.DAG06
