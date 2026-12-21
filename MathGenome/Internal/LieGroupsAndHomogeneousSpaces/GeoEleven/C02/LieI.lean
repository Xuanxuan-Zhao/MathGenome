import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LeafGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ComponentGeneration
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.LieI

set_option linter.overlappingInstances false

open Set Filter Function
open scoped Manifold ContDiff Topology
open SmoothManifolds.LeafData
open Specs.GeoEleven.LieI

namespace GeoEleven.LieI

theorem existsConnectedImmersedSubgroup : existsConnectedImmersedSubgroupType := by
  intro E G _ _ _ _ _ _ _ _ _ _ V F W
  letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  obtain ⟨n, charts, leaf, grp, smoothGroup, S, hS, hV, ⟨d, hd, hd1, hExp⟩, _, _⟩ :=
    LeafGroup.existsLeafGroup (E := E) (G := G) V
  refine ⟨leafSet charts (Module.finrank ℝ V) (1 : G), grp, _, _, _, leaf.connected,
    leaf.charts, leaf.smooth, smoothGroup, S, hV, d, hd, hd1, ?_⟩
  intro X hX
  exact (hS (d X)).trans (hExp X hX)

section
variable {E G A H B K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
  [ChartedSpace A H] [IsManifold 𝓘(ℝ, A) ∞ H] [LieGroup 𝓘(ℝ, A) ∞ H]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [Group K] [TopologicalSpace K] [T2Space K] [SecondCountableTopology K]
  [ChartedSpace B K] [IsManifold 𝓘(ℝ, B) ∞ K] [LieGroup 𝓘(ℝ, B) ∞ K]

private noncomputable abbrev differential (S : Specs.GeoEleven.ImmersedSubgroup.Inclusion A H E G) :
    A →L[ℝ] E := groupHomDifferential (E := A) (F := E) S.inclusion

private theorem differential_injective
    (S : Specs.GeoEleven.ImmersedSubgroup.Inclusion A H E G) :
    Injective (differential S) := by
  intro x y h
  change groupHomDifferential S.inclusion x = groupHomDifferential S.inclusion y at h
  have hx := groupHomDifferential_apply (E := A) (F := E) S.inclusion x
  have hy := groupHomDifferential_apply (E := A) (F := E) S.inclusion y
  exact S.injective_mfderiv 1 ((tangentSpaceCast 𝓘(ℝ, E) _ _).injective
    (hx.symm.trans (h.trans hy)))

private theorem generated [ConnectedSpace H]
    (S : Specs.GeoEleven.ImmersedSubgroup.Inclusion A H E G)
    (U : Set ((differential S).toLinearMap.range)) (hU : U ∈ 𝓝 0) :
    Subgroup.closure ((fun X : (differential S).toLinearMap.range =>
      Exponential.exp (E := E) (G := G) X.val) '' U) = S.inclusion.range := by
  let D := differential S
  let expH : A → H := fun x => Exponential.exp (E := A) x
  let expV : D.toLinearMap.range → G := fun x => Exponential.exp (E := E) x.val
  let W := expH '' (D.rangeRestrict ⁻¹' U)
  have hExp (x : A) : S.inclusion (expH x) = expV (D.rangeRestrict x) :=
    Exponential.map_exp S.inclusion S.smooth x
  have hIm : S.inclusion '' W = expV '' U := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨D.rangeRestrict x, hx, (hExp x).symm⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨x, hx⟩ := v.property
      have h : D.rangeRestrict x = v := Subtype.ext hx
      have hxU : D.rangeRestrict x ∈ U := h.symm ▸ hv
      exact ⟨expH x, ⟨x, hxU, rfl⟩, (hExp x).trans (congrArg expV h)⟩
  have hPre : D.rangeRestrict ⁻¹' U ∈ 𝓝 (0 : A) := by
    apply D.rangeRestrict.continuous.continuousAt.preimage_mem_nhds
    rw [map_zero]
    exact hU
  obtain ⟨d, h0, h1, _, hl, hr, _⟩ := ExpLocal.exists_localLog (E := A) (G := H)
  have hlog : d.symm (1 : H) = 0 := by
    have hp : d.symm (expH 0) = 0 := hl h0
    have he : expH 0 = 1 := Exponential.exp_zero (E := A) (G := H)
    rwa [he] at hp
  have hW : W ∈ 𝓝 (1 : H) := by
    have hc : ContinuousAt (d.symm : H → A) (1 : H) :=
      d.symm.contMDiffOn.continuousOn.continuousAt (d.open_target.mem_nhds h1)
    have hnear : d.symm ⁻¹' (D.rangeRestrict ⁻¹' U) ∈ 𝓝 (1 : H) := by
      apply hc.preimage_mem_nhds
      rw [hlog]
      exact hPre
    filter_upwards [hnear, d.open_target.mem_nhds h1] with y hy hyt
    exact ⟨d.symm y, hy, hr hyt⟩
  change Subgroup.closure (expV '' U) = _
  rw [← hIm, ← MonoidHom.map_closure,
    closure_eq_top_of_connectedLieGroup (E := A) (G := H) hW, Subgroup.map_top]

omit [FiniteDimensional ℝ A] [T2Space H] [SecondCountableTopology H]
  [IsManifold 𝓘(ℝ, A) ∞ H] [FiniteDimensional ℝ B] [T2Space K]
  [SecondCountableTopology K] [IsManifold 𝓘(ℝ, B) ∞ K] in
private theorem smooth_hom_of_smoothAt_one (f : H →* K)
    (hf : ContMDiffAt 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ f 1) :
    ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ f := by
  intro x
  have hx : x⁻¹ * x = 1 := inv_mul_cancel x
  have hp : ContMDiffAt 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ (fun y => f (x⁻¹ * y)) x :=
    (show ContMDiffAt 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ f (x⁻¹ * x) by rwa [hx]).comp x
      contMDiff_mul_left.contMDiffAt
  have he : (fun y => f x * f (x⁻¹ * y)) = (f : H → K) := by
    funext y
    rw [← map_mul, mul_inv_cancel_left]
  rw [← he]
  exact contMDiff_const.contMDiffAt.mul hp

private theorem smooth_over
    (S : Specs.GeoEleven.ImmersedSubgroup.Inclusion A H E G)
    (T : Specs.GeoEleven.ImmersedSubgroup.Inclusion B K E G)
    (f : H →* K) (hf : ∀ x, T.inclusion (f x) = S.inclusion x)
    (hrange : (differential S).toLinearMap.range ≤ (differential T).toLinearMap.range) :
    ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ f := by
  let D := differential S
  let D' := differential T
  let L : A →ₗ[ℝ] B := D.toLinearMap.codRestrictOfInjective D'.toLinearMap
    (differential_injective T) (fun x => hrange ⟨x, rfl⟩)
  have hL (x : A) : D' (L x) = D x := LinearMap.codRestrictOfInjective_comp_apply ..
  let C := L.toContinuousLinearMap
  obtain ⟨d, _, h1, _, _, hd, _⟩ := ExpLocal.exists_localLog (E := A) (G := H)
  let q : H → K := fun y => Exponential.exp (E := B) (C (d.symm y))
  have hq : ContMDiffAt 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ q 1 :=
    ((Exponential.contMDiff_exp (E := B) (G := K)).comp C.contMDiff).contMDiffAt.comp 1
      (d.symm.contMDiffOn.contMDiffAt (d.open_target.mem_nhds h1))
  apply smooth_hom_of_smoothAt_one
  apply (show q =ᶠ[𝓝 1] (f : H → K) from ?_).contMDiffAt_iff.mp hq
  filter_upwards [d.open_target.mem_nhds h1] with y hy
  apply T.injective
  change T.inclusion (Exponential.exp (E := B) (L (d.symm y))) = T.inclusion (f y)
  rw [hf]
  calc
    _ = Exponential.exp (E := E) (D' (L (d.symm y))) :=
      Exponential.map_exp T.inclusion T.smooth _
    _ = Exponential.exp (E := E) (D (d.symm y)) := by rw [hL]
    _ = S.inclusion (Exponential.exp (E := A) (d.symm y)) :=
      (Exponential.map_exp S.inclusion S.smooth _).symm
    _ = S.inclusion y := congrArg S.inclusion (hd hy)

end

theorem immersedSubgroup_generated : immersedSubgroup_generatedType := by
  intro E G _ _ _ _ _ _ _ _ _ _ A H _ _ _ _ _ _ _ _ _ _ _ S V U hU
  exact generated S U hU

theorem connectedImmersedSubgroup_unique : connectedImmersedSubgroup_uniqueType := by
  intro E G _ _ _ _ _ _ _ _ _ _ A H _ _ _ _ _ _ _ _ _ _ _
    B K _ _ _ _ _ _ _ _ _ _ _ S T h
  change (differential S).toLinearMap.range = (differential T).toLinearMap.range at h
  have hrange : S.inclusion.range = T.inclusion.range := by
    rw [← generated S univ univ_mem, ← generated T univ univ_mem, h]
  let f := ((MonoidHom.ofInjective S.injective).trans (MulEquiv.subgroupCongr hrange)).trans
    (MonoidHom.ofInjective T.injective).symm
  have hf (x : H) : T.inclusion (f x) = S.inclusion x := by
    exact congrArg Subtype.val ((MonoidHom.ofInjective T.injective).apply_symm_apply
      ((MonoidHom.ofInjective S.injective).trans (MulEquiv.subgroupCongr hrange) x))
  have hfinv (y : K) : S.inclusion (f.symm y) = T.inclusion y := by
    rw [← hf (f.symm y), f.apply_symm_apply]
  refine ⟨⟨f, smooth_over S T f.toMonoidHom hf h.le,
    smooth_over T S f.symm.toMonoidHom hfinv h.ge⟩, MonoidHom.ext hf, ?_⟩
  intro g hg
  apply Subtype.ext
  ext x
  exact T.injective ((DFunLike.congr_fun hg x).trans (hf x).symm)

end GeoEleven.LieI
