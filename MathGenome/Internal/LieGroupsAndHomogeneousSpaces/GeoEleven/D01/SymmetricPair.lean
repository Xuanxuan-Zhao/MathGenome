import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricPair
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.NaturalGeodesics
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricPairIsometries
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ReductiveLeviCivita
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.NaturalGeodesics
open scoped ContDiff Manifold

namespace GeoEleven.SymmetricPair

open Specs.GeoEleven.SymmetricPair Specs.GeoEleven.NaturalGeodesics
  Specs.GeoEleven.AffineDefs Specs.GeoEleven.ReductiveDefs Specs.GeoEleven.ReductiveTensors
  Specs.GeoEleven.NomizuConstruction Specs.GeoEleven.GlobalSymmetryDefs

open private invariantMetricExtension from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ReductiveLeviCivita
open private component curvature_components component_at_origin from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.NomizuCurvature

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem symmetricPair_conditional.{u,v}
    (natural : naturalGeodesicsType.{u,v}) : symmetricPairType.{u,v} := by
  intro E G _ _ _ _ _ _ _ _ _ _ σ hinv hσ H hlo hhi
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  have hpositive := (SymmetricEigenspaces.intermediate_closed_lieAlgebra σ hσ H hlo hhi).2
  obtain ⟨P, hnegative, _, hbr⟩ :=
    SymmetricEigenspaces.exists_reductivePresentation σ hinv hσ H hlo hhi
  obtain ⟨t, s, B, c, m, hp, hs, hb, e, he, hnatural⟩ := natural H P
  let := t
  let := s
  let := c
  let := m
  refine ⟨t, s, hpositive, P, hnegative, B, c, m, hp, hs, e, he, ?_⟩
  intro g
  refine ⟨?_, ?_⟩
  · intro q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨symmetry, hpoint, _⟩ := GeoEleven.symmetricPairIsometries
      σ hinv hσ H hlo hhi hp g.val g.property a
    exact ⟨symmetry, hpoint⟩
  · have hzero (x y : P.m) : bracketMValue P x y = 0 :=
      Submodule.projectionOnto_apply_right P.isCompl.symm
        ⟨⁅x.val, y.val⁆, hbr x.val y.val x.property y.property⟩
    obtain ⟨metricEquiv, hmetric⟩ := invariantMetricExtension P hs hb e hp he
    let b := metricEquiv g
    have hbNat : IsNaturallyReductiveValue P b.val := by
      refine ⟨b.property, ?_⟩
      intro x y z
      simp [hzero]
    obtain ⟨g', C, α, hg', hLC, _, hreal, _, hspecial⟩ := hnatural b.val b.property
    -- An invariant metric is determined by its inner product at the identity coset.
    have hgg : g' = g := by
      apply metricEquiv.injective
      apply Subtype.ext
      ext x y
      exact (hmetric g' x y).trans (hg' x y)
    subst g'
    have hα (x y : P.m) : α x y = 0 := by
      rw [(hspecial hbNat).1 x y, hzero, smul_zero]
    refine ⟨C, hLC, ?_⟩
    intro x y z X Y Z hx hy hz
    have hcx := (component_at_origin P hb e he X).trans (by rw [hx, e.symm_apply_apply])
    have hcy := (component_at_origin P hb e he Y).trans (by rw [hy, e.symm_apply_apply])
    have hcz := (component_at_origin P hb e he Z).trans (by rw [hz, e.symm_apply_apply])
    have hr := curvature_components P hb hs hp.1 α C hreal X Y Z
    dsimp only at hr
    rw [hcx, hcy, hcz] at hr
    have hh : (bracketHValue P x y).val = ⁅x.val, y.val⁆ :=
      congrArg Subtype.val (Submodule.projectionOnto_apply_left P.isCompl
        ⟨⁅x.val, y.val⁆, hbr x.val y.val x.property y.property⟩)
    have had : Specs.GeoEleven.InfinitesimalAdjoint.adValue (E := E) (G := G)
        (bracketHValue P x y) z = ⁅⁅x.val, y.val⁆, z.val⁆ := by
      change ⁅(bracketHValue P x y).val, z.val⁆ = _
      rw [hh]
    rw [← component_at_origin P hb e he]
    change component P hb (affineCurvatureValue C X Y Z) 1 = _
    simpa only [hα, Submodule.coe_zero, sub_self, sub_zero, zero_sub, had] using hr

end GeoEleven.SymmetricPair

universe v8_closure_fe36c1bdfe93d0e8_u0 v8_closure_fe36c1bdfe93d0e8_u1
theorem _root_.«GeoEleven».«SymmetricPair».«symmetricPair» : _root_.«Specs».«GeoEleven».«SymmetricPair».«symmetricPairType».{v8_closure_fe36c1bdfe93d0e8_u0, v8_closure_fe36c1bdfe93d0e8_u1} :=
  @_root_.«GeoEleven».«SymmetricPair».«symmetricPair_conditional».{v8_closure_fe36c1bdfe93d0e8_u0, v8_closure_fe36c1bdfe93d0e8_u1} (@_root_.«GeoEleven».«NaturalGeodesics».«naturalGeodesics».{v8_closure_fe36c1bdfe93d0e8_u0, v8_closure_fe36c1bdfe93d0e8_u1})
