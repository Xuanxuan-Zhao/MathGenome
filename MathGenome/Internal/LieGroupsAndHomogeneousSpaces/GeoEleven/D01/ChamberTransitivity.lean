import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ChamberTransitivity
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.MirrorTransitivity
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.RestrictedReflections

/-! The restricted hyperplane arrangement and its chamber transport. -/

open Set
open scoped ContDiff Manifold InnerProductSpace

namespace GeoEleven.D01.ChamberTransitivity

open Specs.GeoEleven.D01
open Specs.GeoEleven.D01.ChamberTransitivity
open Specs.GeoEleven.D01.CartanData
open Specs.GeoEleven.D01.RestrictedRootDefs
open Specs.GeoEleven.D01.RestrictedWeyl
open Specs.GeoEleven.D01.RestrictedRotation
open GeoEleven.D01.MirrorChambers

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

/-- Strict and weak restricted-root signs describe the chambers and their closures. -/
theorem chamber_geometry : chamberGeometryType := by
  intro L _ _ _ d a ha
  letI := CartanData.normedAddCommGroup d
  letI := CartanData.innerProductSpace d
  letI := (GeoEleven.D01.RestrictedRoots.finite_restrictedRoots L d a ha).to_subtype
  let forms : restrictedRootsValue L a → (a →ₗ[ℝ] ℝ) := Subtype.val
  have hforms (i : restrictedRootsValue L a) : forms i ≠ 0 := i.property.1
  exact ⟨fun x hx => ⟨component_eq_strictSignRegion forms hforms x hx,
    isOpen_component forms hforms x hx, convex_component forms hforms x hx,
    pos_smul_mem_component forms hforms x hx, closure_component_eq_weakSignRegion forms hforms x hx⟩,
    exists_mem_closure_component forms hforms⟩

section Metric

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (d : Data L) (a : Submodule ℝ L)

private theorem inner_eq_killing (ha : a ≤ pValue L d) (x y : a) :
    letI := CartanData.normedAddCommGroup d
    letI := CartanData.innerProductSpace d
    ⟪x, y⟫_ℝ = killingFormValue L (x : L) (y : L) := by
  have hθ := Module.End.mem_eigenspace_iff.mp (ha y.property)
  change d.theta (y : L) = (-1 : ℝ) • (y : L) at hθ
  change -killingFormValue L (x : L) (d.theta (y : L)) = _
  rw [hθ, neg_one_smul, map_neg, neg_neg]

variable [FiniteDimensional ℝ L]

private theorem reflection_apply_eq (ha : a ≤ pValue L d)
    (χ : a →ₗ[ℝ] ℝ) (hχ : χ ≠ 0) (x : a) :
    letI := CartanData.normedAddCommGroup d
    letI := CartanData.innerProductSpace d
    let H := killingDualValue L d a ha χ
    χ.ker.reflection x = x - (2 * χ x / χ H) • H := by
  letI := CartanData.normedAddCommGroup d
  letI := CartanData.innerProductSpace d
  let H := killingDualValue L d a ha χ
  change χ.ker.reflection x = x - (2 * χ x / χ H) • H
  have hpair (y : a) : ⟪H, y⟫_ℝ = χ y :=
    (inner_eq_killing d a ha H y).trans
      (GeoEleven.D01.RestrictedRotation.killingDual_pairing L d a ha χ y)
  have hH : H ≠ 0 := by
    intro h
    apply hχ
    ext y
    rw [← hpair y, h, inner_zero_left, LinearMap.zero_apply]
  have hden : χ H ≠ 0 := by
    rw [← hpair H]
    exact ne_of_gt (real_inner_self_pos.mpr hH)
  let c := χ x / χ H
  have hc : c * χ H = χ x := div_mul_cancel₀ _ hden
  have hp : x - c • H ∈ χ.ker := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hc, sub_self]
  have hproj : x - c • H = χ.ker.starProjection x := by
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp
    intro y hy
    rw [show x - (x - c • H) = c • H by abel, real_inner_smul_left, hpair,
      LinearMap.mem_ker.mp hy, mul_zero]
  have hc₂ : 2 * χ x / χ H = c + c := by
    dsimp [c]
    ring
  rw [Submodule.reflection_apply, ← hproj, hc₂, add_smul, two_smul]
  abel

end Metric

private def forgetIsometry (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (V ≃ₗᵢ[ℝ] V) →* (V ≃ₗ[ℝ] V) where
  toFun := LinearIsometryEquiv.toLinearEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

attribute [local instance] Specs.GeoEleven.AutomorphismLie.coordinateNorm
  Specs.GeoEleven.AutomorphismLie.coordinateNormedSpace Specs.GeoEleven.AutomorphismLie.endComplete

set_option maxHeartbeats 500000 in
/-- A restricted reflection product carries one chamber to another and fixes
all points in the intersection of their closures. -/
theorem chamber_transitivity : chamberTransitivityType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _
  unfold chamberTransitivityConclusion
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  intro d hcenter A hA a ha
  let ρ := cartanActionValue d A
  let act := actionValue ρ a
  let Γ := WeylGroupValue ρ a
  obtain ⟨_, _, _, hfinite, _, hKilling, hroots⟩ :=
    GeoEleven.D01.RestrictedWeylFinite.restrictedWeylFinite (E := E) (G := G)
      d hcenter A hA a ha
  have hreflection (i : restrictedRootsValue L a) :
      ∃ w : Γ, ∀ x : a, act w x =
        x - (2 * i.val x / i.val (killingDualValue L d a ha.1 i.val)) •
          killingDualValue L d a ha.1 i.val :=
    GeoEleven.D01.RestrictedReflections.contains_reflection (E := E) (G := G)
      d hcenter A hA a ha i.val i.property
  -- Compare the tangent subspace topology with the one used by the arrangement theorem.
  let inheritedTopology : TopologicalSpace a := inferInstance
  have hinherited : inheritedTopology = moduleTopology ℝ a := by
    letI : IsModuleTopology ℝ a := isModuleTopologyOfFiniteDimensional
    exact eq_moduleTopology ℝ a
  letI := CartanData.normedAddCommGroup d
  letI := CartanData.innerProductSpace d
  let normTopology : TopologicalSpace a :=
    (inferInstance : PseudoMetricSpace a).toUniformSpace.toTopologicalSpace
  have htop : normTopology = inheritedTopology := by
    letI : TopologicalSpace a := normTopology
    letI : IsModuleTopology ℝ a := isModuleTopologyOfFiniteDimensional
    exact (eq_moduleTopology ℝ a).trans hinherited.symm
  letI : Finite Γ := hfinite
  letI := (GeoEleven.D01.RestrictedRoots.finite_restrictedRoots L d a ha).to_subtype
  let forms : restrictedRootsValue L a → (a →ₗ[ℝ] ℝ) := Subtype.val
  let R := Subgroup.closure (Set.range fun i => (forms i).ker.reflection)
  let iso : Γ →* (a ≃ₗᵢ[ℝ] a) :=
    { toFun := fun w => (act w).isometryOfInner fun x y => by
        rw [inner_eq_killing d a ha.1, inner_eq_killing d a ha.1]
        exact hKilling w x y
      map_one' := LinearIsometryEquiv.toLinearEquiv_injective act.map_one
      map_mul' := fun w v => LinearIsometryEquiv.toLinearEquiv_injective (act.map_mul w v) }
  let W := iso.range
  letI : Finite W := Finite.of_surjective iso.rangeRestrict iso.rangeRestrict_surjective
  have hdual (w : Γ) (χ : a →ₗ[ℝ] ℝ) (x : a) :
      dualActionValue ρ a w χ (act w x) = χ x := by
    change χ ((act w).symm (act w x)) = χ x
    rw [LinearEquiv.symm_apply_apply]
  have hperm : ∀ g ∈ W, ∀ i, ∃ j,
      g '' ((forms i).ker : Set a) = ((forms j).ker : Set a) := by
    rintro g ⟨w, rfl⟩ i
    let ψ := dualActionValue ρ a w i.val
    let j : restrictedRootsValue L a := ⟨ψ, (hroots w i.val).1.mpr i.property⟩
    refine ⟨j, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact LinearMap.mem_ker.mpr ((hdual w i.val x).trans (LinearMap.mem_ker.mp hx))
    · intro hy
      let x := (act w).symm y
      have hxy : act w x = y := (act w).apply_symm_apply y
      refine ⟨x, LinearMap.mem_ker.mpr ?_, hxy⟩
      rw [← hdual w i.val x, hxy]
      exact LinearMap.mem_ker.mp hy
  have href (i : restrictedRootsValue L a) : (forms i).ker.reflection ∈ W := by
    obtain ⟨w, hw⟩ := hreflection i
    refine ⟨w, LinearIsometryEquiv.ext fun x => ?_⟩
    exact (hw x).trans (reflection_apply_eq d a ha.1 i.val i.property.1 x).symm
  have hregular (w : Γ) : act w '' regularSet forms = regularSet forms := by
    have maps (v : Γ) : MapsTo (act v) (regularSet forms) (regularSet forms) := by
      intro x hx i hi
      let χ := dualActionValue ρ a v⁻¹ i.val
      let j : restrictedRootsValue L a := ⟨χ, (hroots v⁻¹ i.val).1.mpr i.property⟩
      apply hx j
      have hv : act v⁻¹ (act v x) = x := by
        rw [map_inv]
        exact (act v).symm_apply_apply x
      simpa only [hv] using (hdual v⁻¹ i.val (act v x)).trans hi
    apply Subset.antisymm (maps w).image_subset
    intro y hy
    refine ⟨act w⁻¹ y, maps w⁻¹ hy, ?_⟩
    rw [map_inv]
    exact (act w).apply_symm_apply y
  have hmap : R.map (forgetIsometry a) =
      Subgroup.closure (Set.range fun i => (forms i).ker.reflection.toLinearEquiv) := by
    rw [MonoidHom.map_closure, ← Set.range_comp]
    rfl
  refine ⟨?_, hregular, ?_⟩
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨w, hw⟩ := href i
    exact ⟨w, congrArg LinearIsometryEquiv.toLinearEquiv hw⟩
  · intro x hx y hy
    obtain ⟨g, hgR, hgW, himage, hfix⟩ :=
      GeoEleven.D01.MirrorTransitivity.exists_reflection_product forms W
        (fun i => i.property.1) hperm href x hx y hy
    obtain ⟨w, rfl⟩ := hgW
    let C (t : TopologicalSpace a) := @connectedComponentIn a t (regularSet forms) x
    let D (t : TopologicalSpace a) := @connectedComponentIn a t (regularSet forms) y
    change act w '' C normTopology = D normTopology at himage
    change ∀ z ∈ @closure a normTopology (C normTopology) ∩
      @closure a normTopology (D normTopology), act w z = z at hfix
    rw [htop] at himage hfix
    refine ⟨w, ?_, himage, hfix⟩
    rw [← hmap]
    exact Subgroup.mem_map.mpr ⟨iso w, hgR, rfl⟩

end GeoEleven.D01.ChamberTransitivity
