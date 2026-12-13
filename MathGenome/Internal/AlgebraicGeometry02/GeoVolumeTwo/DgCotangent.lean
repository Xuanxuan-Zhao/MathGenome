import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgResolution
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgCotangent

open CategoryTheory DerivedFormalization.Affine
open Specs.DerivedFormalization.Affine.CotangentComplex
open Specs.GeoVolumeTwo.DgCotangent

universe u v

namespace GeoVolumeTwo.DgCotangent

noncomputable section

abbrev differentials := @Specs.GeoVolumeTwo.DgCotangent.differentials.{u,v}
abbrev model := @Specs.GeoVolumeTwo.DgCotangent.model.{u,v}
abbrev cotangent := @Specs.GeoVolumeTwo.DgCotangent.cotangent.{u,v}

theorem basis : Specs.GeoVolumeTwo.DgCotangent.basis.{u,v} :=
  ⟨SemifreeDifferentials.semifreeBasis, SemifreeDifferentials.semifreeAfterBaseChange⟩

theorem semifree : Specs.GeoVolumeTwo.DgCotangent.semifree.{u,v} := by
  intro k _ _ A P a ha
  exact ⟨SemifreeDifferentials.omega_isSemiFree ha,
    fun g => SemifreeDifferentials.baseChange_omega_isSemiFree ha g⟩

theorem comparison : Specs.GeoVolumeTwo.DgCotangent.comparison.{u,v} := by
  intro k _ _ A B f
  exact CotangentComplex.nativeComparison f (DgModels.signedTensor k) (laws B)
    Tensor.moduleTensor_formulas

theorem coherence : Specs.GeoVolumeTwo.DgCotangent.coherence.{u,v} := by
  intro k _ _ A B f C
  letI := Specs.DerivedFormalization.DG.Derived.homotopyCategory (oneObject B) (laws B)
  letI := Specs.DerivedFormalization.DG.DerivedKProjective.derivedCategoryInstance
    (oneObject B) (laws B)
  let Q := Specs.DerivedFormalization.DG.Derived.quotient (oneObject B) (laws B)
  refine ⟨?_, ?_, ?_⟩
  · intro R S g
    exact congrArg Q.map (C.independence (C.lift R S) g)
  · intro R
    exact (congrArg Q.map (C.identity R)).trans (Q.map_id _)
  · intro R S U
    exact (Q.map_comp _ _).symm.trans (congrArg Q.map (C.cocycle R S U))

end
end GeoVolumeTwo.DgCotangent
