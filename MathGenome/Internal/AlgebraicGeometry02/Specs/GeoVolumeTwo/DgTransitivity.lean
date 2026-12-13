import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgCotangent
import MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.Affine.CotangentTransitivity

open CategoryTheory
open Specs.GeoVolumeTwo.DgModels Specs.GeoVolumeTwo.DgCotangent
open Specs.DerivedFormalization.Affine.CotangentComplex (oneObject localizedModel)
open Specs.DerivedFormalization.Affine.CotangentDiagramComparison (Chain)
open Specs.DerivedFormalization.Affine.CotangentTransitivity
open Specs.DerivedFormalization.Affine.ResolvedCotangentSequence (underlying)
open Specs.DerivedFormalization.Affine.DerivedTensor (ScalarExtension)
open Specs.DerivedFormalization.DG.DerivedBimoduleAdjunction (ConeLocalization)
open Specs.DerivedFormalization.DG.DerivedKProjective (derivedCategoryInstance)

universe u v
namespace Specs.GeoVolumeTwo.DgTransitivity

/-- The identified triangle includes the two differential maps and the
boundary transported from the signed cone. Compare its vertices with
any three independently chosen semifree models. -/
def transitivity : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k],
    let T := signedTensor.{u,v} k
    ∃ (K : ∀ A : CDGA.{u,v} k, ConeLocalization (oneObject A) (laws A))
      (E : ∀ {A B : CDGA.{u,v} k} (f : A ⟶ B),
        ScalarExtension T (underlying f) (laws A) (laws B))
      (N : ∀ A : CDGA.{u,v} k, Naturality (K A) T),
    ∀ X : Chain.{u,v} k, Nonempty (ResolvedChain T X) ∧
      ∀ R : ResolvedChain T X,
        IdentifiesCotangentTriangle (K X.C) (E X.second) R ((N X.C).triangle X R (𝟙 X.C)) ∧
        ∀ (P : SemifreeResolution X.first) (Q : SemifreeResolution (X.first ≫ X.second))
          (S : SemifreeResolution X.second),
        letI := derivedCategoryInstance (oneObject X.B) (laws X.B)
        letI := derivedCategoryInstance (oneObject X.C) (laws X.C)
        let F := (E X.second).functor
        Nonempty (F.obj (localizedModel (laws X.B) R.resolution.P T) ≅
          F.obj (localizedModel (laws X.B) (model P) T)) ∧
        Nonempty (localizedModel (laws X.C) R.absoluteModel T ≅
          localizedModel (laws X.C) (model Q) T) ∧
        Nonempty (localizedModel (laws X.C) R.relativeModel T ≅
          localizedModel (laws X.C) (model S) T)

end Specs.GeoVolumeTwo.DgTransitivity
