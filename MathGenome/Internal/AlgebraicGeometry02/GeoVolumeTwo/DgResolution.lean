import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgModels
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgResolution

open CategoryTheory
open DerivedFormalization.Affine
open GeoVolumeTwo.DgModels

universe u v t

namespace GeoVolumeTwo.DgResolution

open private resolution_exists semifree_flat coproductIsColimit tensorMap_induced
  tensorMap_over_base augmentationComparisons resolutionComparisons modelZigzags
  affineDiagrams moduleComputations from
  MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.TensorResolutionComparison

theorem resolutionExists : Specs.GeoVolumeTwo.DgResolution.resolutionExists.{u,v} := by
  intro k _ _ A B f
  exact resolution_exists f

theorem lifting : Specs.GeoVolumeTwo.DgResolution.lifting.{u,v} :=
  Semifree.exists_lift_of_surjective_quasiIso

theorem flatness : Specs.GeoVolumeTwo.DgResolution.flatness.{u,v} := by
  intro k _ _ A B f h
  exact semifree_flat f h

theorem modelLaws : Specs.GeoVolumeTwo.DgResolution.modelLaws.{u,v} := by
  intro k _ _
  refine ⟨Tensor.moduleTensor_formulas, Tensor.moduleTensor_second,
    Tensor.moduleTensor_preserves, Tensor.moduleTensor_comparisons,
    Tensor.algebra_tensor_construction, fun f g => ⟨coproductIsColimit f g⟩, ?_⟩
  intro A B C B' C' f g f' g' b c hb hc
  exact ⟨tensorMap_induced b c hb hc, tensorMap_over_base b c hb hc⟩

theorem enlargement : Specs.GeoVolumeTwo.DgResolution.enlargement.{u,v,t} := by
  refine ⟨DerivedTensor.liftNonpositive, DerivedTensor.coefficientTensor,
    DerivedTensor.coefficientDerived, ?_⟩
  intro k _ _ A
  exact ⟨DerivedTensor.tensorCoefficientComparison.{u,v,t} A⟩

theorem comparisons : Specs.GeoVolumeTwo.DgResolution.comparisons.{u,v} := by
  intro k _ _
  exact ⟨augmentationComparisons, resolutionComparisons, modelZigzags, affineDiagrams⟩

theorem computes : Specs.GeoVolumeTwo.DgResolution.computes.{u,v} := by
  intro k _ _ A
  exact ⟨⟨DerivedFormalization.RightDGModule.instCategoryK _, rfl⟩, moduleComputations A⟩

private theorem invertProjection {k : Type u} [Field k] [CharZero k]
    {P B : CDGA.{u,v} k} (p : P ⟶ B) (hp : NonpositiveCDGA.IsQuasiIso p) :
    IsIso ((spec k).map p.op) := by
  have : (spec k).IsLocalization (NonpositiveCDGA.quasiIsomorphisms.{u,v} k).op :=
    Localization.isLocalization_op
  exact Localization.inverts (spec k) (NonpositiveCDGA.quasiIsomorphisms.{u,v} k).op _ hp

theorem projections : Specs.GeoVolumeTwo.DgResolution.projections.{u,v} := by
  intro k _ _ A B C P Q a b p q hp hq X Z
  have : IsIso (X.map p.op) := invertProjection p hp
  have : IsIso (X.map q.op) := invertProjection q hq
  let i := (coproduct k).inl a b
  let j := (coproduct k).inr a b
  have h : a ≫ i = b ≫ j := ((coproduct k).formulas a b).base
  refine ⟨X.map i.op ≫ inv (X.map p.op), X.map j.op ≫ inv (X.map q.op),
    by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id],
    by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id], ?_⟩
  rw [op_comp, op_comp, X.map_comp, X.map_comp, Category.assoc, Category.assoc,
    IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc, ← X.map_comp, ← X.map_comp,
    ← op_comp, ← op_comp, h]

theorem projectionNaturality : Specs.GeoVolumeTwo.DgResolution.projectionNaturality.{u,v} := by
  intro k _ _ B P P' Z Z' p p' i i' b s hp hb hi X l l' hl hl'
  have : IsIso (X.map p.op) := invertProjection p hp
  apply (cancel_mono (X.map p.op)).mp
  rw [Category.assoc, hl, ← X.map_comp, ← op_comp, hi, ← hb, op_comp, X.map_comp,
    op_comp, X.map_comp, ← Category.assoc, hl']

end GeoVolumeTwo.DgResolution
