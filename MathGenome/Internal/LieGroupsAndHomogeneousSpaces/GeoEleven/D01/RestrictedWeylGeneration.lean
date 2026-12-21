import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedWeylGeneration
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ChamberTransitivity
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.RestrictedRegularFree
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Homeomorph.Lemmas

open Set
open scoped ContDiff Manifold BigOperators

namespace GeoEleven.D01.RestrictedWeylGeneration

open Specs.GeoEleven.D01
open Specs.GeoEleven.AutomorphismLie
open Specs.GeoEleven.D01.CartanData Specs.GeoEleven.D01.RestrictedRootDefs
open Specs.GeoEleven.D01.RestrictedWeyl
open Specs.GeoEleven.D01.RestrictedWeylGeneration
open GeoEleven.D01.MirrorChambers

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete

set_option backward.isDefEq.respectTransparency false
set_option linter.overlappingInstances false
set_option linter.style.haveILetI false

private theorem mul_image {W V : Type*} [Group W] [AddCommGroup V] [Module ℝ V]
    (act : W →* V ≃ₗ[ℝ] V) (v w : W) (s : Set V) :
    act (v * w) '' s = act v '' (act w '' s) := by
  rw [Set.image_image, map_mul]
  rfl

/-- Summing the orbit over one period preserves all strict signs and produces
a fixed vector. The positive normalization factor is unnecessary for a cone. -/
private theorem exists_fixed_mem_of_stabilizes {W V ι : Type*} [Group W] [Finite W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (act : W →* V ≃ₗ[ℝ] V) (forms : ι → V →ₗ[ℝ] ℝ) {x : V}
    (hx : x ∈ strictSignRegion forms x) {w : W}
    (hw : act w '' strictSignRegion forms x = strictSignRegion forms x) :
    ∃ z ∈ strictSignRegion forms x, act w z = z := by
  let f : ℕ → V := fun i => act (w ^ i) x
  have hmem (i : ℕ) : f i ∈ strictSignRegion forms x := by
    induction i with
    | zero => simpa [f] using hx
    | succ i ih =>
      have hm := Set.mem_image_of_mem (act w) ih
      rw [hw] at hm
      simpa only [f, pow_succ', map_mul, LinearEquiv.mul_apply] using hm
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos w).ne'
  change orderOf w = n + 1 at hn
  have hwrap : f (n + 1) = f 0 := by
    rw [← hn]
    simp only [f, pow_orderOf_eq_one, pow_zero]
  let z : V := ∑ i ∈ Finset.range (n + 1), f i
  refine ⟨z, ?_, ?_⟩
  · intro j
    rw [show z = ∑ i ∈ Finset.range (n + 1), f i from rfl, map_sum, Finset.mul_sum]
    exact Finset.sum_pos (fun i _ => hmem i j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  · have hshift (i : ℕ) : act w (f i) = f (i + 1) := by
      simp only [f, pow_succ', map_mul, LinearEquiv.mul_apply]
    calc
      act w z = ∑ i ∈ Finset.range (n + 1), f (i + 1) := by
        simp only [z, map_sum, hshift]
      _ = z := by
        apply add_right_cancel (b := f 0)
        calc
          _ = ∑ i ∈ Finset.range ((n + 1) + 1), f i :=
            (Finset.sum_range_succ' f (n + 1)).symm
          _ = z + f 0 := by rw [Finset.sum_range_succ, hwrap]

set_option maxHeartbeats 500000 in
theorem restrictedWeylGeneration : restrictedWeylGenerationType := by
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
  obtain ⟨_, _, _, hfinite, hfaithful, hKilling, _⟩ :=
    GeoEleven.D01.RestrictedWeylFinite.restrictedWeylFinite (E := E) (G := G)
      d hcenter A hA a ha
  letI : Finite W := hfinite
  -- The arrangement geometry uses the Cartan norm topology. Compare it with
  -- the inherited topology used for the Weyl action.
  let inheritedTopology : TopologicalSpace a := inferInstance
  have hinherited : inheritedTopology = moduleTopology ℝ a := by
    letI : IsModuleTopology ℝ a := isModuleTopologyOfFiniteDimensional
    exact eq_moduleTopology ℝ a
  let actionHomeomorph (w : W) : a ≃ₜ a := (act w).toContinuousLinearEquiv.toHomeomorph
  letI := CartanData.normedAddCommGroup d
  letI := CartanData.innerProductSpace d
  let forms : restrictedRootsValue L a → (a →ₗ[ℝ] ℝ) := Subtype.val
  let regular := regularSet forms
  let normTopology : TopologicalSpace a :=
    (inferInstance : PseudoMetricSpace a).toUniformSpace.toTopologicalSpace
  have htop : normTopology = inheritedTopology := by
    letI : TopologicalSpace a := normTopology
    letI : IsModuleTopology ℝ a := isModuleTopologyOfFiniteDimensional
    exact (eq_moduleTopology ℝ a).trans hinherited.symm
  let C : a → Set a := @connectedComponentIn a inheritedTopology regular
  let R := Subgroup.closure (Set.range fun i => (forms i).ker.reflection.toLinearEquiv)
  obtain ⟨hR, hregular, htransport⟩ :=
    GeoEleven.D01.ChamberTransitivity.chamber_transitivity (E := E) (G := G)
      d hcenter A hA a ha
  have hregular' (w : W) : act w '' regular = regular := hregular w
  obtain ⟨hgeometry, hcover⟩ :=
    GeoEleven.D01.ChamberTransitivity.chamber_geometry L d a ha
  have hstabilizer {x : a} (hx : x ∈ regular) {w : W} (hw : act w '' C x = C x) :
      w = 1 := by
    have hsign : C x = strictSignRegion forms x := by
      have h := (hgeometry x hx).1
      change @connectedComponentIn a normTopology regular x = strictSignRegion forms x at h
      rwa [htop] at h
    have hxC : x ∈ C x := @mem_connectedComponentIn a inheritedTopology x regular hx
    have hxsign : x ∈ strictSignRegion forms x := hsign ▸ hxC
    rw [hsign] at hw
    obtain ⟨z, hz, hfix⟩ := exists_fixed_mem_of_stabilizes act forms hxsign hw
    have hzreg : isRegularValue L a z := by
      have hzc : z ∈ C x := hsign.symm ▸ hz
      have hsubset : C x ⊆ regular := @connectedComponentIn_subset a inheritedTopology regular x
      have hzr : z ∈ regular := hsubset hzc
      exact fun χ hχ => hzr ⟨χ, hχ⟩
    exact GeoEleven.D01.RestrictedRegularFree.restrictedRegularFree (E := E) (G := G)
      d hcenter A hA a ha z hzreg w hfix
  have hunique {x y : a} (hx : x ∈ regular) {v w : W}
      (hv : act v '' C x = C y) (hw : act w '' C x = C y) : v = w := by
    have hstab : act (w⁻¹ * v) '' C x = C x := by
      rw [mul_image, hv, ← hw, ← mul_image, inv_mul_cancel, map_one]
      exact Set.image_id (C x)
    exact (inv_mul_eq_one.mp (hstabilizer hx hstab)).symm
  refine ⟨hfaithful, hKilling, ?_, le_antisymm ?_ hR⟩
  · intro x hx y hy
    obtain ⟨w, _, hw, _⟩ := htransport x hx y hy
    exact ⟨w, hw, fun v hv => hunique hx hv hw⟩
  · rintro _ ⟨w, rfl⟩
    change act w ∈ R
    obtain ⟨x, hx, _⟩ := hcover (0 : a)
    have hy : act w x ∈ regular :=
      hregular' w ▸ Set.mem_image_of_mem (act w) hx
    have hw : act w '' C x = C (act w x) := by
      have h := @Homeomorph.image_connectedComponentIn a a inheritedTopology inheritedTopology
        regular (actionHomeomorph w) x hx
      change act w '' C x =
        @connectedComponentIn a inheritedTopology (act w '' regular) (act w x) at h
      rwa [hregular' w] at h
    obtain ⟨v, hvR, hv, _⟩ := htransport x hx (act w x) hy
    rwa [← hunique hx hv hw]

end GeoEleven.D01.RestrictedWeylGeneration
