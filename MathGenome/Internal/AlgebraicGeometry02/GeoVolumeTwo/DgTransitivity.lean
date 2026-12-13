import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgCotangent
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgTransitivity
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.CotangentTransitivity

open CategoryTheory DerivedFormalization.Affine
open Specs.GeoVolumeTwo.DgModels Specs.GeoVolumeTwo.DgCotangent
open Specs.DerivedFormalization.Affine.CotangentComplex (oneObject)
open Specs.DerivedFormalization.Affine.CotangentDiagramComparison (adjunctionConeLocalization)
open Specs.DerivedFormalization.Affine.CotangentTransitivity
open Specs.DerivedFormalization.Affine.ResolvedCotangentSequence (underlying)
open Specs.DerivedFormalization.DG.DerivedKProjective (derivedCategoryInstance)

open private scalarExtensionModel from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.DerivedTensor
open private coneLocalization from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.DG.LocalizedBimoduleExactness

universe u v
namespace GeoVolumeTwo.DgTransitivity

set_option maxHeartbeats 1000000 in
theorem transitivity : Specs.GeoVolumeTwo.DgTransitivity.transitivity.{u,v} := by
  intro k _ _
  let T := signedTensor.{u,v} k
  let K (A : CDGA.{u,v} k) :=
    adjunctionConeLocalization (coneLocalization.{u,v,0} (oneObject A) (laws A))
  let E {A B : CDGA.{u,v} k} (f : A ⟶ B) := scalarExtensionModel (underlying f)
  let N (A : CDGA.{u,v} k) : Naturality (K A) T :=
    Classical.choice (CotangentTransitivity.naturalSequenceTriangles T
      Tensor.moduleTensor_formulas Tensor.moduleTensor_comparisons A (laws A) (K A))
  refine ⟨K, @E, N, ?_⟩
  intro X
  constructor
  · obtain ⟨P⟩ := DgResolution.resolutionExists X.first
    obtain ⟨Q⟩ := DgResolution.resolutionExists (P.augmentation ≫ X.second)
    obtain ⟨R, _⟩ := CotangentTransitivity.resolvedChainsExist T Tensor.moduleTensor_formulas
      Tensor.moduleTensor_comparisons Tensor.algebra_tensor_construction (X := X)
      ⟨model P, model Q, differentials (P.base ≫ Q.base)⟩
    exact ⟨R⟩
  intro R
  refine ⟨CotangentTransitivity.identifiedTriangles (laws X.B) (laws X.C) (K X.C)
    (E X.second) R ((N X.C).triangle X R (𝟙 X.C)), ?_⟩
  intro P Q S
  let := derivedCategoryInstance (oneObject X.B) (laws X.B)
  let := derivedCategoryInstance (oneObject X.C) (laws X.C)
  obtain ⟨a⟩ := DgCotangent.comparison X.first
  obtain ⟨b⟩ := DgCotangent.comparison (X.first ≫ X.second)
  obtain ⟨c⟩ := DgCotangent.comparison X.second
  exact ⟨⟨(E X.second).functor.mapIso (a.derivedIso R.resolution.P (model P))⟩,
    ⟨b.derivedIso R.absoluteModel (model Q)⟩, ⟨c.derivedIso R.relativeModel (model S)⟩⟩

end GeoVolumeTwo.DgTransitivity
