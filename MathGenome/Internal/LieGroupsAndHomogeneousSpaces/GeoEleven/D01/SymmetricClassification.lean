import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricClassification
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricProduct
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricTypeTopology
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricDuality
open scoped ContDiff Manifold

namespace GeoEleven.SymmetricClassification

open Specs.GeoEleven.SymmetricClassification
open Specs.GeoEleven.SymmetricDuality (dualityType)
open Specs.GeoEleven.SymmetricProduct (IsNonflatFactor)
open Specs.GeoEleven.ProductCurvature (Geometry)
open Specs.GeoEleven.CurvatureDefs Specs.GeoEleven.HolonomyDefs

open private parallel_of_symmetry from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricProduct

private theorem classifyFactor.{u} (hDuality : dualityType.{0,u})
    (A : Geometry.{u,0}) (hA : IsNonflatFactor A) : HasClassification A := by
  obtain ⟨hconn, hsc, hc, hs, ⟨p, hp⟩, hLC, hirr⟩ := hA
  letI := hconn
  letI := hsc
  have hn : ¬ IsFlatValue A.curvature := fun h ↦ hp (h p)
  have hpar := parallel_of_symmetry A hs
  obtain ⟨_, c, hc0, hRic, hCompact, hExp⟩ :=
    D01.SymmetricTypeTopology.topology A.metric A.connection A.curvature
      A.leviCivita A.represents hpar hn hc p (hirr p)
  refine ⟨c, hc0, hRic, hCompact, ?_, ?_⟩
  · intro hneg q
    obtain ⟨_, D, _⟩ := hExp hneg q
    exact ⟨D⟩
  · intro q
    obtain ⟨c', _, hRic', original, dual, hsign, hisotropy, hreal⟩ :=
      hDuality A.metric A.connection A.curvature A.leviCivita A.represents hs hn q (hirr q)
    have hscalar : c' = c := by
      obtain ⟨x, hx⟩ :=
        (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)
          (M := TangentSpace 𝓘(ℝ, A.Model) q)).mp (hirr q).1
      exact mul_right_cancel₀ (A.metric.pos q x hx).ne'
        ((hRic' q x x).symm.trans (hRic q x x))
    subst c'
    refine ⟨original, dual, hsign, hisotropy, ?_⟩
    obtain ⟨F, G, normF, scalarF, finiteF, groupG, topG, hausdorffG, countableG,
      scG, chartsG, smoothG, lieG, mark, σ, _, _, _, H, _, _, scQ,
      hausdorffQ, countableQ, B, chartsQ, smoothQ, _, action, metric, t,
      _, ht, hsQ, hcQ, D, S, hD, hrep, hpQ, hnQ, hiQ, hcurv, hric, hsignQ,
      effective, _, hiso⟩ := hreal
    let dualGeometry : Geometry.{0,0} :=
      { Model := B
        Space := G ⧸ H
        modelNorm := inferInstance
        modelScalar := inferInstance
        finiteModel := inferInstance
        topology := inferInstance
        hausdorff := hausdorffQ
        secondCountable := countableQ
        charts := chartsQ
        smooth := smoothQ
        metric := metric.val
        connection := D
        leviCivita := hD
        curvature := S
        represents := hrep }
    exact ⟨dualGeometry, QuotientGroup.mk (1 : G), t, scQ, hcQ, hsQ, hpQ, hnQ,
      hiQ, ht, hcurv, hric, hsignQ, effective, hiso⟩

theorem classification_conditional.{u,v} (hDuality : dualityType.{0,u}) :
    classificationType.{u,v} := by
  intro E M _ _ _ _ _ _ _ _ _ _ g hs
  obtain ⟨P, F, as, f, hP, hF, hAs, hf⟩ := SymmetricProduct.decomposition g hs
  exact ⟨P, F, as, f, hP, hF,
    fun A h ↦ ⟨hAs A h, classifyFactor hDuality A (hAs A h)⟩, hf⟩

theorem classification_halfSpace_conditional.{u} (hDuality : dualityType.{0,u}) :
    classificationHalfSpaceType.{u} := by
  intro n _ M _ _ _ _ _ _ _ g hs
  obtain ⟨P, F, as, f, hP, hF, hAs, hf⟩ := SymmetricProduct.decomposition_halfSpace g hs
  exact ⟨P, F, as, f, hP, hF,
    fun A h ↦ ⟨hAs A h, classifyFactor hDuality A (hAs A h)⟩, hf⟩

end GeoEleven.SymmetricClassification

universe v8_closure_c302525cbcd7ed55_u0 v8_closure_c302525cbcd7ed55_u1
theorem _root_.«GeoEleven».«SymmetricClassification».«classification» : _root_.«Specs».«GeoEleven».«SymmetricClassification».«classificationType».{v8_closure_c302525cbcd7ed55_u0, v8_closure_c302525cbcd7ed55_u1} :=
  @_root_.«GeoEleven».«SymmetricClassification».«classification_conditional».{v8_closure_c302525cbcd7ed55_u0, v8_closure_c302525cbcd7ed55_u1} (@_root_.«GeoEleven».«SymmetricDuality».«duality».{0, v8_closure_c302525cbcd7ed55_u0})
theorem _root_.«GeoEleven».«SymmetricClassification».«classification_halfSpace» : _root_.«Specs».«GeoEleven».«SymmetricClassification».«classificationHalfSpaceType».{v8_closure_c302525cbcd7ed55_u0} :=
  @_root_.«GeoEleven».«SymmetricClassification».«classification_halfSpace_conditional».{v8_closure_c302525cbcd7ed55_u0} (@_root_.«GeoEleven».«SymmetricDuality».«duality».{0, v8_closure_c302525cbcd7ed55_u0})
