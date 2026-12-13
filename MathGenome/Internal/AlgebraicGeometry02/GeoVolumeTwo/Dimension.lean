import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Dimension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineDimensionHeight
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralSchemeDimension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GenericFibreDimensionBound
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SchemeComponentDimensions
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FieldExtensionDimension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ConstructibleImages
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiberDimensionOnSource
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperFiberDimension
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

open AlgebraicGeometry CategoryTheory
open SchemeFoundations.Specs.IntegralSchemeDimension
open Specs.GeoVolumeTwo.Dimension
open Specs.SchemeFoundations.SchemeDimensionAtPoint

universe u v
namespace GeoVolumeTwo.Dimension

theorem affineHeight_conditional : affineHeight.{u,v} :=
  @SchemeFoundations.AffineDimensionHeight.affine_height.{u,v}

theorem integralDimension_conditional : integralDimension.{u} :=
  @SchemeFoundations.IntegralSchemeDimension.dimension.{u}

theorem stalkDimension_conditional : stalkDimension.{u} :=
  @SchemeFoundations.IntegralSchemeDimension.stalk_dimension.{u}

theorem openDimension_conditional : openDimension.{u} :=
  @SchemeFoundations.IntegralSchemeDimension.open_dimension.{u}

theorem genericFiberBound_conditional : genericFiberBound.{u} :=
  @SchemeFoundations.GenericFibreDimensionBound.genericFibreDimensionBound.{u}

theorem componentStructure_conditional : componentStructure.{u} :=
  @SchemeFoundations.SchemeComponentDimensions.reducedComponentStructure.{u}

theorem dimensionSupComponents_conditional : dimensionSupComponents.{u} :=
  @SchemeFoundations.SchemeComponentDimensions.dimensionSupComponents.{u}

theorem dimensionMaxComponent_conditional : dimensionMaxComponent.{u} :=
  @SchemeFoundations.SchemeComponentDimensions.dimensionMaxComponent.{u}

theorem dimensionBaseChange_conditional : dimensionBaseChange.{u} :=
  @SchemeFoundations.FieldExtensionDimension.dimension_base_change.{u}

theorem constructibleImage_conditional : constructibleImage.{u} :=
  @SchemeFoundations.isConstructible_image_of_finiteType.{u}

theorem finiteLocalFiberDimension_conditional : finiteLocalFiberDimension.{u} :=
  @SchemeFoundations.FiberDimensionOnSource.finiteFiberDimensionAt.{u}

theorem finiteFiberDimension_conditional : finiteFiberDimension.{u} :=
  @SchemeFoundations.ProperFiberDimension.finiteFiberDimension.{u}

theorem fiberDimensionEqBotIff_conditional : fiberDimensionEqBotIff.{u} :=
  @SchemeFoundations.ProperFiberDimension.fiberDimensionEqBotIff.{u}

theorem fiberDimensionGtLocus_conditional : fiberDimensionGtLocus.{u} :=
  @SchemeFoundations.ProperFiberDimension.fiberDimensionGtLocus.{u}

theorem properFiberSemicontinuous_conditional : properFiberSemicontinuous.{u} :=
  @SchemeFoundations.ProperFiberDimension.upperSemicontinuousFiberDimension.{u}

open private componentIsIntegral from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DimensionAtPointComponents

theorem componentIntegral_conditional : componentIntegral.{u} := by
  intro X C
  exact componentIsIntegral C

theorem incidenceDimension_conditional : incidenceDimension.{u} := by
  intro k _ Z B _ _ z b _ _ _ _
  let := functionFieldAlgebra z
  let := functionFieldAlgebra b
  intro ext tower
  obtain ⟨d, hd, hz⟩ := SchemeFoundations.IntegralSchemeDimension.dimension k Z z
  obtain ⟨m, hm, hb⟩ := SchemeFoundations.IntegralSchemeDimension.dimension k B b
  have h := trdeg_add_eq k B.functionField (A := Z.functionField)
  rw [hb, hz] at h
  have le : Algebra.trdeg B.functionField Z.functionField ≤ (d : Cardinal) :=
    (le_add_self).trans_eq h
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (le.trans_lt Cardinal.natCast_lt_aleph0)
  rw [hn, ← Nat.cast_add] at h
  have he : m + n = d := Nat.cast_injective h
  exact ⟨m, n, hm, hn, he.symm ▸ hd⟩

theorem localFiberSemicontinuous_conditional : localFiberSemicontinuous.{u} := by
  intro X S f _
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro b
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  change fiberDimensionAtValue f x < b at hx
  obtain ⟨d, hd⟩ := finiteLocalFiberDimension_conditional f x
  rw [hd] at hx
  exact ⟨{y | fiberDimensionAtValue f y ≤ (d : WithBot ℕ∞)},
    fun _ hy => lt_of_le_of_lt hy hx,
    SchemeFoundations.FiberDimensionOnSource.isOpen_fiberDimensionAt_le f d, hd.le⟩

end GeoVolumeTwo.Dimension

universe v8_closure_361c33fb94eae53d_u0 v8_closure_361c33fb94eae53d_u1
theorem _root_.«GeoVolumeTwo».«Dimension».«affineHeight» : _root_.«Specs».«GeoVolumeTwo».«Dimension».«affineHeight».{v8_closure_361c33fb94eae53d_u0, v8_closure_361c33fb94eae53d_u1} :=
  @_root_.«GeoVolumeTwo».«Dimension».«affineHeight_conditional».{v8_closure_361c33fb94eae53d_u0, v8_closure_361c33fb94eae53d_u1}
theorem _root_.«GeoVolumeTwo».«Dimension».«componentIntegral» : _root_.«Specs».«GeoVolumeTwo».«Dimension».«componentIntegral».{v8_closure_361c33fb94eae53d_u0} :=
  @_root_.«GeoVolumeTwo».«Dimension».«componentIntegral_conditional».{v8_closure_361c33fb94eae53d_u0}
theorem _root_.«GeoVolumeTwo».«Dimension».«componentStructure» : _root_.«Specs».«GeoVolumeTwo».«Dimension».«componentStructure».{v8_closure_361c33fb94eae53d_u0} :=
  @_root_.«GeoVolumeTwo».«Dimension».«componentStructure_conditional».{v8_closure_361c33fb94eae53d_u0}
theorem _root_.«GeoVolumeTwo».«Dimension».«constructibleImage» : _root_.«Specs».«GeoVolumeTwo».«Dimension».«constructibleImage».{v8_closure_361c33fb94eae53d_u0} :=
  @_root_.«GeoVolumeTwo».«Dimension».«constructibleImage_conditional».{v8_closure_361c33fb94eae53d_u0}
theorem _root_.«GeoVolumeTwo».«Dimension».«dimensionBaseChange» : _root_.«Specs».«GeoVolumeTwo».«Dimension».«dimensionBaseChange».{v8_closure_361c33fb94eae53d_u0} :=
  @_root_.«GeoVolumeTwo».«Dimension».«dimensionBaseChange_conditional».{v8_closure_361c33fb94eae53d_u0}
theorem _root_.«GeoVolumeTwo».«Dimension».«dimensionMaxComponent» : _root_.«Specs».«GeoVolumeTwo».«Dimension».«dimensionMaxComponent».{v8_closure_361c33fb94eae53d_u0} :=
  @_root_.«GeoVolumeTwo».«Dimension».«dimensionMaxComponent_conditional».{v8_closure_361c33fb94eae53d_u0}
theorem _root_.«GeoVolumeTwo».«Dimension».«dimensionSupComponents» : _root_.«Specs».«GeoVolumeTwo».«Dimension».«dimensionSupComponents».{v8_closure_361c33fb94eae53d_u0} :=
  @_root_.«GeoVolumeTwo».«Dimension».«dimensionSupComponents_conditional».{v8_closure_361c33fb94eae53d_u0}
theorem _root_.«GeoVolumeTwo».«Dimension».«fiberDimensionEqBotIff» : _root_.«Specs».«GeoVolumeTwo».«Dimension».«fiberDimensionEqBotIff».{v8_closure_361c33fb94eae53d_u0} :=
  @_root_.«GeoVolumeTwo».«Dimension».«fiberDimensionEqBotIff_conditional».{v8_closure_361c33fb94eae53d_u0}
theorem _root_.«GeoVolumeTwo».«Dimension».«fiberDimensionGtLocus» : _root_.«Specs».«GeoVolumeTwo».«Dimension».«fiberDimensionGtLocus».{v8_closure_361c33fb94eae53d_u0} :=
  @_root_.«GeoVolumeTwo».«Dimension».«fiberDimensionGtLocus_conditional».{v8_closure_361c33fb94eae53d_u0}
theorem _root_.«GeoVolumeTwo».«Dimension».«finiteFiberDimension» : _root_.«Specs».«GeoVolumeTwo».«Dimension».«finiteFiberDimension».{v8_closure_361c33fb94eae53d_u0} :=
  @_root_.«GeoVolumeTwo».«Dimension».«finiteFiberDimension_conditional».{v8_closure_361c33fb94eae53d_u0}
theorem _root_.«GeoVolumeTwo».«Dimension».«finiteLocalFiberDimension» : _root_.«Specs».«GeoVolumeTwo».«Dimension».«finiteLocalFiberDimension».{v8_closure_361c33fb94eae53d_u0} :=
  @_root_.«GeoVolumeTwo».«Dimension».«finiteLocalFiberDimension_conditional».{v8_closure_361c33fb94eae53d_u0}
theorem _root_.«GeoVolumeTwo».«Dimension».«genericFiberBound» : _root_.«Specs».«GeoVolumeTwo».«Dimension».«genericFiberBound».{v8_closure_361c33fb94eae53d_u0} :=
  @_root_.«GeoVolumeTwo».«Dimension».«genericFiberBound_conditional».{v8_closure_361c33fb94eae53d_u0}
theorem _root_.«GeoVolumeTwo».«Dimension».«incidenceDimension» : _root_.«Specs».«GeoVolumeTwo».«Dimension».«incidenceDimension».{v8_closure_361c33fb94eae53d_u0} :=
  @_root_.«GeoVolumeTwo».«Dimension».«incidenceDimension_conditional».{v8_closure_361c33fb94eae53d_u0}
theorem _root_.«GeoVolumeTwo».«Dimension».«integralDimension» : _root_.«Specs».«GeoVolumeTwo».«Dimension».«integralDimension».{v8_closure_361c33fb94eae53d_u0} :=
  @_root_.«GeoVolumeTwo».«Dimension».«integralDimension_conditional».{v8_closure_361c33fb94eae53d_u0}
theorem _root_.«GeoVolumeTwo».«Dimension».«localFiberSemicontinuous» : _root_.«Specs».«GeoVolumeTwo».«Dimension».«localFiberSemicontinuous».{v8_closure_361c33fb94eae53d_u0} :=
  @_root_.«GeoVolumeTwo».«Dimension».«localFiberSemicontinuous_conditional».{v8_closure_361c33fb94eae53d_u0}
theorem _root_.«GeoVolumeTwo».«Dimension».«openDimension» : _root_.«Specs».«GeoVolumeTwo».«Dimension».«openDimension».{v8_closure_361c33fb94eae53d_u0} :=
  @_root_.«GeoVolumeTwo».«Dimension».«openDimension_conditional».{v8_closure_361c33fb94eae53d_u0}
theorem _root_.«GeoVolumeTwo».«Dimension».«properFiberSemicontinuous» : _root_.«Specs».«GeoVolumeTwo».«Dimension».«properFiberSemicontinuous».{v8_closure_361c33fb94eae53d_u0} :=
  @_root_.«GeoVolumeTwo».«Dimension».«properFiberSemicontinuous_conditional».{v8_closure_361c33fb94eae53d_u0}
theorem _root_.«GeoVolumeTwo».«Dimension».«stalkDimension» : _root_.«Specs».«GeoVolumeTwo».«Dimension».«stalkDimension».{v8_closure_361c33fb94eae53d_u0} :=
  @_root_.«GeoVolumeTwo».«Dimension».«stalkDimension_conditional».{v8_closure_361c33fb94eae53d_u0}
