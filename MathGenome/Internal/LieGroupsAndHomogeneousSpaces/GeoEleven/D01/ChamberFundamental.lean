import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ChamberFundamental
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.RestrictedWeylGeneration

open Set
open scoped ContDiff Manifold

namespace GeoEleven.D01.ChamberFundamental

open Specs.GeoEleven.D01
open Specs.GeoEleven.AutomorphismLie
open Specs.GeoEleven.D01.CartanData Specs.GeoEleven.D01.RestrictedRootDefs
open Specs.GeoEleven.D01.RestrictedWeyl
open Specs.GeoEleven.D01.ChamberFundamental
open GeoEleven.D01.MirrorChambers

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete

set_option backward.isDefEq.respectTransparency false
set_option linter.overlappingInstances false
set_option linter.style.haveILetI false

/-- A closed restricted Weyl chamber contains exactly one point of each orbit,
including orbits of points on the walls. -/
theorem chamberFundamental : chamberFundamentalType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  intro d hcenter A hA a ha
  let ρ := cartanActionValue d A
  let act := actionValue ρ a
  let W := WeylGroupValue ρ a
  let actionHomeomorph (w : W) : a ≃ₜ a := (act w).toContinuousLinearEquiv.toHomeomorph
  let forms : restrictedRootsValue L a → (a →ₗ[ℝ] ℝ) := Subtype.val
  let regular : Set a :=
    letI := CartanData.normedAddCommGroup d
    letI := CartanData.innerProductSpace d
    regularSet forms
  let C := connectedComponentIn regular
  obtain ⟨_, _, hsimple, _⟩ :=
    GeoEleven.D01.RestrictedWeylGeneration.restrictedWeylGeneration (E := E) (G := G)
      d hcenter A hA a ha
  obtain ⟨_, hregular, htransport⟩ :=
    GeoEleven.D01.ChamberTransitivity.chamber_transitivity (E := E) (G := G)
      d hcenter A hA a ha
  -- The arrangement cover is stated in the Cartan norm topology.
  let inheritedTopology : TopologicalSpace a := inferInstance
  have hinherited : inheritedTopology = moduleTopology ℝ a := by
    letI : IsModuleTopology ℝ a := isModuleTopologyOfFiniteDimensional
    exact eq_moduleTopology ℝ a
  have hcover (y : a) : ∃ x ∈ regular, y ∈ closure (C x) := by
    letI := CartanData.normedAddCommGroup d
    letI := CartanData.innerProductSpace d
    let normTopology : TopologicalSpace a :=
      (inferInstance : PseudoMetricSpace a).toUniformSpace.toTopologicalSpace
    have htop : normTopology = inheritedTopology := by
      letI : TopologicalSpace a := normTopology
      letI : IsModuleTopology ℝ a := isModuleTopologyOfFiniteDimensional
      exact (eq_moduleTopology ℝ a).trans hinherited.symm
    obtain ⟨_, h⟩ := GeoEleven.D01.ChamberTransitivity.chamber_geometry L d a ha
    obtain ⟨x, hx, hy⟩ := h y
    change y ∈ @closure a normTopology (@connectedComponentIn a normTopology regular x) at hy
    rw [htop] at hy
    exact ⟨x, hx, hy⟩
  have image_component (w : W) {x : a} (hx : x ∈ regular) :
      act w '' C x = C (act w x) := by
    have h := (actionHomeomorph w).image_connectedComponentIn hx
    change act w '' C x = connectedComponentIn (act w '' regular) (act w x) at h
    rwa [hregular w] at h
  have image_closed_component (w : W) {x x' : a} (h : act w '' C x = C x') :
      act w '' closure (C x) = closure (C x') := by
    have himage := (actionHomeomorph w).image_closure (C x)
    change act w '' closure (C x) = closure (act w '' C x) at himage
    exact himage.trans (congrArg closure h)
  intro x hx y
  change ∃! z : a, z ∈ closure (C x) ∧ ∃ w : W, act w y = z
  obtain ⟨x₀, hx₀, hy⟩ := hcover y
  obtain ⟨u, _, hu, _⟩ := htransport x₀ hx₀ x hx
  have hrep : act u y ∈ closure (C x) := by
    rw [← image_closed_component u hu]
    exact mem_image_of_mem (act u) hy
  refine ⟨act u y, ⟨hrep, u, rfl⟩, ?_⟩
  rintro z ⟨hz, v, rfl⟩
  let w : W := v * u⁻¹
  have hwpoint : act w (act u y) = act v y := by
    rw [show w = v * u⁻¹ from rfl, map_mul, LinearEquiv.mul_apply, map_inv]
    exact congrArg (act v) ((act u).symm_apply_apply y)
  have hwx : act w x ∈ regular := by
    rw [← show act w '' regular = regular from hregular w]
    exact mem_image_of_mem (act w) hx
  have hwc := image_component w hx
  obtain ⟨t, _, ht, hfix⟩ := htransport (act w x) hwx x hx
  have hv' : act v y ∈ closure (C (act w x)) := by
    rw [← image_closed_component w hwc, ← hwpoint]
    exact mem_image_of_mem (act w) hrep
  have htv : act t (act v y) = act v y := hfix _ ⟨hv', hz⟩
  have hcomp : act (t * w) '' C x = C x := by
    calc
      act (t * w) '' C x = act t '' (act w '' C x) := by
        rw [Set.image_image, map_mul]
        rfl
      _ = C x := by rw [hwc]; exact ht
  have hone : act (1 : W) '' C x = C x := by
    rw [map_one]
    exact Set.image_id _
  have htw : t * w = 1 := (hsimple x hx x hx).unique hcomp hone
  calc
    act v y = act t (act v y) := htv.symm
    _ = act (t * w) (act u y) := by rw [map_mul, LinearEquiv.mul_apply, hwpoint]
    _ = act u y := by rw [htw, map_one]; rfl

end GeoEleven.D01.ChamberFundamental
