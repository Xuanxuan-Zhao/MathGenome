import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Curves

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.LineBundleSpecs (unit)
universe u
noncomputable section

namespace GeoVolumeTwo.Curves

abbrev IsCurve : Specs.GeoVolumeTwo.Curves.curvePredicateType.{u} :=
  @GeoVolumeTwo.IsCurve.{u}

abbrev IsIntegralCurve : Specs.GeoVolumeTwo.Curves.curvePredicateType.{u} :=
  @GeoVolumeTwo.IsIntegralCurve.{u}

abbrev HasDimensionAtMostOne : Specs.GeoVolumeTwo.Curves.HasDimensionAtMostOneType.{u} :=
  @GeoVolumeTwo.HasDimensionAtMostOne.{u}

abbrev IsSmoothRelativeCurve : Specs.GeoVolumeTwo.Curves.IsSmoothRelativeCurveType.{u} :=
  @GeoVolumeTwo.IsSmoothRelativeCurve.{u}

abbrev IsSmoothCurve : Specs.GeoVolumeTwo.Curves.curvePredicateType.{u} :=
  @GeoVolumeTwo.IsSmoothCurve.{u}

abbrev IsProjectiveCurve : Specs.GeoVolumeTwo.Curves.curvePredicateType.{u} :=
  @GeoVolumeTwo.IsProjectiveCurve.{u}

abbrev IsSmoothProperCurve : Specs.GeoVolumeTwo.Curves.curvePredicateType.{u} :=
  @GeoVolumeTwo.IsSmoothProperCurve.{u}

abbrev IsSmoothProjectiveCurve : Specs.GeoVolumeTwo.Curves.curvePredicateType.{u} :=
  @GeoVolumeTwo.IsSmoothProjectiveCurve.{u}

abbrev genus : Specs.GeoVolumeTwo.Curves.genusType.{u} :=
  @GeoVolumeTwo.genus.{u}

abbrev lineBundleDegree : Specs.GeoVolumeTwo.Curves.lineBundleDegreeType.{u} :=
  @GeoVolumeTwo.lineBundleDegree.{u}

abbrev cartierDegree : Specs.GeoVolumeTwo.Curves.cartierDegreeType.{u} :=
  @GeoVolumeTwo.cartierDegree.{u}

abbrev HasRelativeDegree : Specs.GeoVolumeTwo.Curves.HasRelativeDegreeType.{u} :=
  @GeoVolumeTwo.HasRelativeDegree.{u}

variable {k : Type u} [Field k] {X : Scheme.{u}}

theorem integralCurve_iff (p : X ⟶ Spec (CommRingCat.of k)) :
    IsIntegralCurve p ↔ IsIntegral X ∧ IsCurve p := by
  change (IsIntegral X ∧ LocallyOfFiniteType p ∧ QuasiCompact p ∧
    topologicalKrullDim X = 1) ↔ IsIntegral X ∧ LocallyOfFiniteType p ∧ QuasiCompact p ∧
      ∀ C ∈ irreducibleComponents X, topologicalKrullDim C = 1
  refine and_congr_right fun hX => ?_
  have : IsIntegral X := hX
  have hd := (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq
  simp only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff, forall_eq, hd]

theorem smoothRelativeCurve_baseChange {B T : Scheme.{u}} (Y : Over B) (g : T ⟶ B)
    (h : IsSmoothRelativeCurve Y.hom) : IsSmoothRelativeCurve (structureMap Y g) := by
  have : SmoothOfRelativeDimension 1 Y.hom := h
  change SmoothOfRelativeDimension 1 (pullback.snd Y.hom g)
  infer_instance

theorem genus_eq (p : X ⟶ Spec (CommRingCat.of k)) :
    genus p = cohomologyDimension p (unit X) 1 := rfl

theorem lineBundleDegree_eq (p : X ⟶ Spec (CommRingCat.of k)) (L : LineBundle X)
    (hL : HasFiniteCohomology p L.val) (hO : HasFiniteCohomology p (unit X)) :
    lineBundleDegree p L = eulerCharacteristic p L.val hL - eulerCharacteristic p (unit X) hO :=
  rfl

end GeoVolumeTwo.Curves
