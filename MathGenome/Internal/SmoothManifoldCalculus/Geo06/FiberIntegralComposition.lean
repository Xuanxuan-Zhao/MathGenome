import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberIntegralComposition
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CompositeVerticalOrientation
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CompositeFiberContraction
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.ProductsAndSigns
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.VerticalBundle
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMapClasses
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentDifferential
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CompositeFiberContraction
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CompositeVerticalOrientation
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberIntegralBaseChange
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedSubmersionFubini
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothFiberIntegration
/-! Composition of proper oriented submersions, GEO-06 D04.05. -/

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open scoped TensorProduct

namespace Geo06.FiberIntegralComposition

open _root_.SmoothManifolds (ModelKind manifoldContDiffAt_comp)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.MapClassData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ConstantRankData
open Specs.Geo06.FiberIntegralComposition
open Specs.Geo06.VerticalBundle Specs.Geo06.OrientedFiberIntegral
open Specs.Geo06.TangentDifferential (differentialValue)
open Bundle

universe u

private theorem smooth_comp
    {m n d : ℕ} {a b c : ModelKind} {E B C : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace C]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {U : SmoothManifold d c C}
    {p : E → B} {q : B → C} (hp : IsSmoothMap S T p) (hq : IsSmoothMap T U q) :
    IsSmoothMap S U (q ∘ p) :=
  fun x => manifoldContDiffAt_comp T.smoothStructure.property.1.1 (hp x) (hq (p x))

private theorem differential_comp
    {m n d : ℕ} {a b c : ModelKind} {E B C : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace C]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {U : SmoothManifold d c C}
    {p : E → B} {q : B → C}
    (hp : IsSmoothMap S T p) (hq : IsSmoothMap T U q)
    (hqp : IsSmoothMap S U (q ∘ p)) (x : E) :
    differentialValue S U (q ∘ p) hqp x =
      (differentialValue T U q hq (p x)).comp (differentialValue S T p hp x) :=
  (Geo06.TangentDifferential.differential_comp_eq S T U p q hp hq x).choose_spec

private theorem submersion_comp
    {m n d : ℕ} {a b c : ModelKind} {E B C : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace C]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {U : SmoothManifold d c C}
    {p : E → B} {q : B → C} (hp : IsSmoothMap S T p) (hq : IsSmoothMap T U q)
    (sp : IsSubmersion S T p) (sq : IsSubmersion T U q) :
    IsSubmersion S U (q ∘ p) := by
  have hqp := smooth_comp hp hq
  intro x
  apply (Geo06.ManifoldMapClasses.smooth_tangent_invariants S U (q ∘ p) hqp x).2.2.mpr
  rw [differential_comp hp hq hqp x]
  exact ((Geo06.ManifoldMapClasses.smooth_tangent_invariants T U q hq (p x)).2.2.mp
    (sq (p x))).comp
    ((Geo06.ManifoldMapClasses.smooth_tangent_invariants S T p hp x).2.2.mp (sp x))

theorem composite_fiber_submersion_conditional : composite_fiber_submersionType.{u} := by
  intro m n d a b c E B C _ _ _ S T U p q hp hq P hU hqsub hqproper ps qs
  refine ⟨smooth_comp hp hq, ⟨hU, submersion_comp hp hq P.submersion hqsub,
    ?_, ?_⟩, qs.comp ps⟩
  · obtain ⟨D, hD, hsub⟩ := P.boundary_submersion
    exact ⟨D, hD, submersion_comp (smooth_comp hD.1 hp) hq hsub hqsub⟩
  · intro K hK
    exact P.proper _ (hqproper _ hK)

open private tangent_map_smooth smooth_factor_through_inclusion from MathGenome.Internal.SmoothManifoldCalculus.Geo06.VerticalBundle

section
variable {m n d : ℕ} {a b c : ModelKind} {E B C : Type u}
  [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace C]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B} {U : SmoothManifold d c C}
  {p : E → B} {q : B → C}
  {hp : IsSmoothMap S T p} {hq : IsSmoothMap T U q} {hqp : IsSmoothMap S U (q ∘ p)}

/-- Inclusion of the kernel of dp in the kernel of d(q ∘ p). -/
private def kernelInclusion (x : E) :
    verticalSpace S T p hp x →ₗ[ℝ] verticalSpace S U (q ∘ p) hqp x :=
  (verticalSpace S T p hp x).subtype.codRestrict _
    (fun v => by
      have h : differentialValue S T p hp x v.val = 0 := v.property
      change differentialValue S U (q ∘ p) hqp x v.val = 0
      rw [differential_comp hp hq hqp x, LinearMap.comp_apply, h, map_zero])

/-- Restriction of dp to the kernel of d(q ∘ p), with image in the kernel of dq. -/
private def kernelQuotient (x : E) :
    verticalSpace S U (q ∘ p) hqp x →ₗ[ℝ] verticalSpace T U q hq (p x) :=
  ((differentialValue S T p hp x).comp
    (verticalSpace S U (q ∘ p) hqp x).subtype).codRestrict _
    (fun v => by
      have h : differentialValue S U (q ∘ p) hqp x v.val = 0 := v.property
      rw [differential_comp hp hq hqp x, LinearMap.comp_apply] at h
      exact h)

private theorem smooth_kernelInclusion
    (Vp : VerticalTangentBundle S T p hp) (Vqp : VerticalTangentBundle S U (q ∘ p) hqp) :
    letI := Vp.space.topology
    letI := Vqp.space.topology
    IsSmoothMap Vp.space.bundle.totalManifold Vqp.space.bundle.totalManifold
      (fun z => ⟨z.proj, kernelInclusion (hq := hq) z.proj z.snd⟩) := by
  letI := Vp.space.topology
  letI := Vqp.space.topology
  have hVp := (letI := Vp.source.realization.space.topology; Vp.inclusion.smooth)
  letI := Vqp.source.realization.space.topology
  have hid : IsSmoothMap S S id :=
    fun x => (Geo06.TangentDifferential.differential_id_eq S x).choose x
  have hid_eq (x : E) : differentialValue S S id hid x = LinearMap.id :=
    (Geo06.TangentDifferential.differential_id_eq S x).choose_spec
  let A := Vp.space.bundle
  let B₀ := Vqp.space.bundle
  let D := Vqp.source.realization.space.bundle
  have ht := tangent_map_smooth Vp.source.realization Vqp.source.realization id hid
  have hJ : IsSmoothMap A.totalManifold D.totalManifold
      (fun z => ⟨z.proj, z.snd.val⟩) := by
    have h := @smooth_comp _ _ _ _ _ _ _ _ _ Vp.space.topology
      Vp.source.realization.space.topology Vqp.source.realization.space.topology
      _ _ _ _ _ hVp ht
    convert h using 1
    funext z
    simp only [Function.comp_apply, id_eq, hid_eq, LinearMap.id_apply, Vp.inclusion_eq]
    rfl
  let J : SmoothBundleMorphism A D := ⟨fun x => (verticalSpace S T p hp x).subtype, hJ⟩
  exact smooth_factor_through_inclusion A B₀ D Vqp.inclusion J (fun x => (Vqp.exact x).1)
    (kernelInclusion (hq := hq)) (fun x v => by rw [Vqp.inclusion_eq]; rfl)

private theorem smooth_kernelQuotient
    (Vq : VerticalTangentBundle T U q hq) (Vqp : VerticalTangentBundle S U (q ∘ p) hqp)
    (P : letI := Vq.space.topology; PullbackBundle Vq.space.bundle S p) :
    letI := Vq.space.topology
    letI := Vqp.space.topology
    letI := P.space.topology
    IsSmoothMap Vqp.space.bundle.totalManifold P.space.bundle.totalManifold
      (fun z => ⟨z.proj, kernelQuotient (hp := hp) z.proj z.snd⟩) := by
  letI := Vq.space.topology
  letI := Vqp.space.topology
  letI := P.space.topology
  letI := Vq.source.realization.space.topology
  letI := Vqp.source.realization.space.topology
  let D := Vq.source.realization.space.bundle
  obtain ⟨F⟩ := Geo06.SmoothBundleOperations.exists_pullback D S p hp
  letI := F.space.topology
  let A := Vqp.space.bundle
  let B₀ := P.space.bundle
  have hI₀ : IsSmoothMap B₀.totalManifold D.totalManifold
      (fun z => ⟨p z.proj, z.snd.val⟩) := by
    have h := smooth_comp P.canonical_smooth Vq.inclusion.smooth
    convert h using 1
    funext z
    simp only [Function.comp_apply, Vq.inclusion_eq]
    rfl
  have hI := SmoothManifolds.BundleOperations.pullback_smooth_lift D F
    B₀.totalManifold TotalSpace.proj (fun z => z.snd.val) B₀.projection_smooth hI₀
  let I : SmoothBundleMorphism B₀ F.space.bundle :=
    ⟨fun x => (verticalSpace T U q hq (p x)).subtype, hI⟩
  have ht := tangent_map_smooth Vqp.source.realization Vq.source.realization p hp
  have hJ₀ : IsSmoothMap A.totalManifold D.totalManifold
      (fun z => ⟨p z.proj, differentialValue S T p hp z.proj z.snd.val⟩) := by
    have h := smooth_comp Vqp.inclusion.smooth ht
    convert h using 1
    funext z
    simp only [Function.comp_apply, Vqp.inclusion_eq]
    rfl
  have hJ := SmoothManifolds.BundleOperations.pullback_smooth_lift D F
    A.totalManifold TotalSpace.proj (fun z => differentialValue S T p hp z.proj z.snd.val)
    A.projection_smooth hJ₀
  let J : SmoothBundleMorphism A F.space.bundle :=
    ⟨fun x => (differentialValue S T p hp x).comp (verticalSpace S U (q ∘ p) hqp x).subtype,
      hJ⟩
  exact smooth_factor_through_inclusion A B₀ F.space.bundle I J
    (fun x => (verticalSpace T U q hq (p x)).injective_subtype)
    (kernelQuotient (hp := hp)) (fun _ _ => rfl)

end

theorem composite_vertical_sequence_conditional : composite_vertical_sequenceType.{u} := by
  intro m n d a b c E B C _ _ _ S T U p q hp hq hqp Vp Vq Vqp
  letI := Vp.space.topology
  letI := Vq.space.topology
  letI := Vqp.space.topology
  obtain ⟨P⟩ := Geo06.SmoothBundleOperations.exists_pullback Vq.space.bundle S p hp
  letI := P.space.topology
  refine ⟨{ pullback := P
            inclusion := ⟨kernelInclusion (hq := hq), smooth_kernelInclusion Vp Vqp⟩
            quotient := ⟨kernelQuotient (hp := hp), smooth_kernelQuotient Vq Vqp P⟩
            inclusion_eq := fun _ _ => rfl
            quotient_eq := fun _ _ => rfl
            exact := ?_ }⟩
  intro x
  refine ⟨?_, ?_, ?_⟩
  · intro v w h
    apply Subtype.ext
    exact congrArg (fun z : verticalSpace S U (q ∘ p) hqp x => z.val) h
  · ext v
    constructor
    · rintro ⟨w, rfl⟩
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      exact w.property
    · intro hv
      have hz : differentialValue S T p hp x v.val = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp hv)
      exact ⟨⟨v.val, hz⟩, rfl⟩
  · intro w
    letI := Vp.target.realization.space.topology
    letI := Vp.source.realization.space.topology
    letI := Vp.pullback.space.topology
    have hs := (Vp.exact x).2.2
    rw [Vp.differential_eq x] at hs
    obtain ⟨v, hv⟩ := hs w.val
    have hz : differentialValue S U (q ∘ p) hqp x v = 0 := by
      rw [differential_comp hp hq hqp x, LinearMap.comp_apply, hv]
      exact w.property
    exact ⟨⟨v, hz⟩, Subtype.ext hv⟩

open private append_eq_of_lift_difference from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral
open SmoothManifolds.OrientationProductData
open SmoothManifolds.OrientationProducts (determinantSumMap_bijective orderedWedge_basis)

private theorem split_exact_bijective
    {K L Q : Type u} [AddCommGroup K] [Module ℝ K] [AddCommGroup L] [Module ℝ L]
    [AddCommGroup Q] [Module ℝ Q]
    (i : K →ₗ[ℝ] L) (proj : L →ₗ[ℝ] Q) (σ : Q →ₗ[ℝ] L)
    (hi : Function.Injective i) (hker : LinearMap.range i = LinearMap.ker proj)
    (hσ : Function.RightInverse σ proj) :
    Function.Bijective (σ.coprod i) := by
  have hzero (v : K) : proj (i v) = 0 :=
    LinearMap.mem_ker.mp (hker ▸ LinearMap.mem_range_self i v)
  refine ⟨?_, ?_⟩
  · rintro ⟨v, w⟩ ⟨v', w'⟩ heq
    change σ v + i w = σ v' + i w' at heq
    have hv := congrArg proj heq
    simp only [map_add, hσ _, hzero, add_zero] at hv
    subst v'
    exact Prod.ext rfl (hi (add_left_cancel heq))
  · intro z
    have hz : z - σ (proj z) ∈ LinearMap.range i := by
      rw [hker, LinearMap.mem_ker, map_sub, hσ, sub_self]
    obtain ⟨w, hw⟩ := hz
    refine ⟨(proj z, w), ?_⟩
    change σ (proj z) + i w = z
    rw [hw, add_comm, sub_add_cancel]

private def splitDeterminant
    {K L Q : Type u} [AddCommGroup K] [Module ℝ K] [AddCommGroup L] [Module ℝ L]
    [AddCommGroup Q] [Module ℝ Q] [Module.Finite ℝ K] [Module.Finite ℝ Q]
    {r s : ℕ} (hr : Module.finrank ℝ K = r) (hs : Module.finrank ℝ Q = s)
    (e : (Q × K) ≃ₗ[ℝ] L) :
    ((⋀[ℝ]^s Q) ⊗[ℝ] (⋀[ℝ]^r K)) ≃ₗ[ℝ] (⋀[ℝ]^(s + r) L) :=
  (LinearEquiv.ofBijective (determinantSumMap s r Q K)
    (determinantSumMap_bijective s r Q K hs hr)).trans (determinantMap (s + r) e)

private theorem ordered_determinant_of_split
    {K L Q : Type u} [AddCommGroup K] [Module ℝ K] [AddCommGroup L] [Module ℝ L]
    [AddCommGroup Q] [Module ℝ Q] [Module.Finite ℝ K] [Module.Finite ℝ Q]
    {r s : ℕ} (i : K →ₗ[ℝ] L) (proj : L →ₗ[ℝ] Q) (σ : Q →ₗ[ℝ] L)
    (hr : Module.finrank ℝ K = r) (hs : Module.finrank ℝ Q = s)
    (hi : Function.Injective i) (hker : LinearMap.range i = LinearMap.ker proj)
    (hσ : Function.RightInverse σ proj) (e : (Q × K) ≃ₗ[ℝ] L)
    (he : ∀ z, e z = σ z.1 + i z.2) :
    IsOrderedDeterminant i proj (splitDeterminant hr hs e) := by
  let J : K →ₗ[ℝ] proj.ker := i.codRestrict proj.ker
    (fun v => hker ▸ LinearMap.mem_range_self i v)
  have hJsurj : Function.Surjective J := by
    intro z
    have hz : z.val ∈ i.range := by rw [hker]; exact z.property
    obtain ⟨v, hv⟩ := hz
    exact ⟨v, Subtype.ext hv⟩
  let eJ := LinearEquiv.ofBijective J
    ⟨fun v w h => hi (congrArg Subtype.val h), hJsurj⟩
  letI : Module.Finite ℝ proj.ker := Module.Finite.of_surjective J hJsurj
  have hrJ := eJ.finrank_eq.symm.trans hr
  intro v w lift hlift
  change exteriorPower.map (s + r) e.toLinearMap
      (orderedWedge s r Q K (exteriorPower.ιMulti ℝ s v) (exteriorPower.ιMulti ℝ r w)) = _
  rw [orderedWedge_basis, exteriorPower.map_apply_ιMulti]
  have hslots :
      e.toLinearMap ∘ Fin.append (fun j => (v j, 0)) (fun j => (0, w j)) =
        Fin.append (fun j => σ (v j)) (fun j => i (w j)) := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Function.comp_apply, Fin.append_left]
      simpa only [LinearEquiv.coe_coe, Prod.fst, Prod.snd, map_zero, add_zero] using he (v j, 0)
    · simp only [Function.comp_apply, Fin.append_right]
      simpa only [LinearEquiv.coe_coe, Prod.fst, Prod.snd, map_zero, zero_add] using he (0, w j)
  rw [hslots]
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro φ
  rw [map_sub]
  apply sub_eq_zero.mpr
  exact append_eq_of_lift_difference proj.ker hrJ
    (φ.compAlternatingMap (exteriorPower.ιMulti ℝ (s + r)))
    (fun j => σ (v j)) lift (fun j => J (w j))
    (fun j => by rw [LinearMap.mem_ker, map_sub, hσ, hlift, sub_self])

theorem ordered_determinant_conditional : ordered_determinantType.{u} := by
  intro K L Q _ _ _ _ _ _ _ _ r s i proj hr hs hi hker hproj
  obtain ⟨σ, hσ₀⟩ := proj.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hproj)
  have hσ : Function.RightInverse σ proj := LinearMap.ext_iff.mp hσ₀
  let e := LinearEquiv.ofBijective (σ.coprod i) (split_exact_bijective i proj σ hi hker hσ)
  let D := splitDeterminant hr hs e
  have hprop := ordered_determinant_of_split i proj σ hr hs hi hker hσ e (fun _ => rfl)
  refine ⟨D, hprop, ?_⟩
  intro D' hD'
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro v w
  let f (z : ⋀[ℝ]^r K) := (TensorProduct.mk ℝ (⋀[ℝ]^s Q) (⋀[ℝ]^r K)).flip z
  have hv (z : Fin r → K) :
      D'.toLinearMap.comp (f (exteriorPower.ιMulti ℝ r z)) =
        D.toLinearMap.comp (f (exteriorPower.ιMulti ℝ r z)) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro u
    change D' (exteriorPower.ιMulti ℝ s u ⊗ₜ[ℝ] exteriorPower.ιMulti ℝ r z) = _
    exact (hD' u z (σ ∘ u) (fun j => hσ (u j))).trans
      (hprop u z (σ ∘ u) (fun j => hσ (u j))).symm
  let g := TensorProduct.mk ℝ (⋀[ℝ]^s Q) (⋀[ℝ]^r K) v
  have hw : D'.toLinearMap.comp g = D.toLinearMap.comp g := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro z
    change D' (v ⊗ₜ[ℝ] exteriorPower.ιMulti ℝ r z) = _
    exact LinearMap.congr_fun (hv z) v
  exact LinearMap.congr_fun hw w

/-- Specialize the quotient-first orientation to the same vertical bundles
and smooth arrows used in the composition formula. -/
theorem composite_orientation_conditional
    (orient : Specs.Geo06.CompositeVerticalOrientation.composite_orientationType.{u}) :
    composite_orientationType.{u} := by
  intro m n d a b c E B C _ _ _ S T U p q hp hq hqp Vp Vq Vqp A op oq
  letI := Vp.space.topology
  letI := Vq.space.topology
  letI := Vqp.space.topology
  letI := A.pullback.space.topology
  exact orient A.pullback A.inclusion A.quotient A.exact A.inclusion_eq A.quotient_eq op oq

theorem fiber_integral_composition_below_rank_conditional :
    fiber_integral_composition_below_rankType.{u} := by
  intro d c C _ U k r s h
  have hneg : ¬ 0 ≤ (k : ℤ) - (r : ℤ) - (s : ℤ) := by omega
  simpa only [DegreeField, ite_eq_right hneg] using (inferInstance : Subsingleton PUnit)


open Specs.Geo06.FiberIntegralBaseChange
open Specs.Geo06.RegularLevelSubmanifolds (fiber)

theorem composite_fiber_pullback_conditional
    (pullback : pullback_fiber_submersionType.{u}) : composite_fiber_pullbackType.{u} := by
  intro m n d a b c E B C _ _ _ S T U p q hp hq hqp Vp Vq Vqp op H ps y Gq Gqp hbdry
  have hGq : intrinsicBoundary Gq.manifold = ∅ := by rw [Gq.boundary, hbdry, Set.preimage_empty]
  obtain ⟨P, hP, ho⟩ := pullback Gq.manifold op H ps Subtype.val Gq.tangent.inclusion_smooth hGq
  let f := compositeFiberEquiv p q y
  refine ⟨P, hP, ho, ?_, ?_⟩
  · apply (P.universal Gqp.manifold f).mpr
    refine ⟨?_, Gqp.tangent.inclusion_smooth⟩
    apply (Gq.smoothness Gqp.manifold (fun z => (f z).val.1)).mpr
    change IsSmoothMap Gqp.manifold T (p ∘ (Subtype.val : fiber (q ∘ p) y → E))
    exact smooth_comp Gqp.tangent.inclusion_smooth hp
  · apply (Gqp.smoothness P.manifold f.symm).mpr
    exact P.smooth_to_source

private theorem fiberSubmersion_of_boundaryless
    {n d : ℕ} {b c : ModelKind} {B C : Type u}
    [TopologicalSpace B] [TopologicalSpace C]
    {T : SmoothManifold n b B} {U : SmoothManifold d c C} {q : B → C}
    (hT : intrinsicBoundary T = ∅) (hU : intrinsicBoundary U = ∅)
    (hq : IsSubmersion T U q) (hproper : IsProper q) :
    IsFiberSubmersion T U q := by
  refine ⟨hU, hq, ?_, hproper⟩
  obtain ⟨D, hD⟩ := SmoothManifolds.BoundaryRegularLevels.natural_boundary_exists T
  refine ⟨D, hD, fun x => ?_⟩
  exact False.elim (show x.val ∈ (∅ : Set B) by rw [← hT]; exact x.property)

open SmoothManifolds.ExteriorData SmoothManifolds.ExteriorDerivativeData
  SmoothManifolds.FormPullbackData SmoothManifolds.LocalIntegrationData
  SmoothManifolds.OrientationData

private theorem regularField_change_cotangent
    {m : ℕ} {a : ModelKind} {E : Type u} [TopologicalSpace E]
    {S : SmoothManifold m a E} {k : ℕ} {ω : Field S k} (C D : CotangentBundle S) :
    IsRegularField C ⊤ k ω → IsRegularField D ⊤ k ω := by
  intro h e he
  have heq : (fun p : e.source => fun I : Index m k => coefficients D k e he ω p I) =
      (fun p : e.source => fun I : Index m k => coefficients C k e he ω p I) := by
    funext p I
    have hcoord := SmoothManifolds.TangentBundle.chartCoordinates_unique
      (D.tangent.fiberCoordinates.isCoordinates e he p.val p.property)
      (C.tangent.fiberCoordinates.isCoordinates e he p.val p.property)
    exact congrArg (fun J : TangentSpace S p.val ≃ₗ[ℝ] Euclidean m =>
      (((Pi.basisFun ℝ (Fin m)).map J.symm).dualBasis.exteriorPower k).repr (ω p.val) I) hcoord
  exact Eq.mp (congrArg (LocallyContDiffAlong ⊤ (fun p : e.source => (e p.val).val))
    heq.symm) (h e he)

private theorem regularField_castDegree
    {m : ℕ} {a : ModelKind} {E : Type u} [TopologicalSpace E]
    {S : SmoothManifold m a E} {k l : ℕ} (h : k = l) {ω : Field S k}
    (C : CotangentBundle S) (hw : IsRegularField C ⊤ k ω) :
    IsRegularField C ⊤ l (castFieldDegree h ω) := by
  subst l
  exact hw

open Specs.Geo06.SmoothFiberIntegration (fiber_integral_smoothType)
open Specs.Geo06.OrientedIntegration (integralValue)

/-- The two scalar evaluations reduce to integrals of the corresponding top
forms on the compact composite and intermediate fibers. -/
private theorem composite_integral_evaluations
    (hsmooth : fiber_integral_smoothType.{u})
    {m n d : ℕ} {a b c : ModelKind} {E B C : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace C]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {U : SmoothManifold d c C}
    {p : E → B} {q : B → C}
    {hp : IsSmoothMap S T p} {hq : IsSmoothMap T U q} {hqp : IsSmoothMap S U (q ∘ p)}
    {Vp : VerticalTangentBundle S T p hp} {Vq : VerticalTangentBundle T U q hq}
    {Vqp : VerticalTangentBundle S U (q ∘ p) hqp}
    {op : VerticalOrientation Vp} {oq : VerticalOrientation Vq} {oqp : VerticalOrientation Vqp}
    (P : IsFiberSubmersion S T p) (Q : IsFiberSubmersion T U q)
    (R : IsFiberSubmersion S U (q ∘ p))
    {l : ℕ} (ω : Field S ((l + (n - d)) + (m - n)))
    (hw : IsRegularField Vp.source ⊤ ((l + (n - d)) + (m - n)) ω)
    (h : (l + (n - d)) + (m - n) = l + (m - d)) {y : C}
    (Gq : FiberGeometry Vq y) (Gqp : FiberGeometry Vqp y) (v : Fin l → TangentSpace U y) :
    let β := fiberIntegralInDegree op (l := l + (n - d)) ω
    let ω' := castFieldDegree h ω
    ∃ (aq : Orientation Gq.manifold) (α : CompactTopForm Gq.manifold)
      (aqp : Orientation Gqp.manifold) (η : CompactTopForm Gqp.manifold),
      aq.val = fiberRay Gq oq ∧ aqp.val = fiberRay Gqp oqp ∧
      IsFiberForm Gq β v α.field ∧ IsFiberForm Gqp ω' v η.field ∧
      evaluate (TangentSpace U y) l (fiberIntegralInDegree oq β y) v = integralValue aq α ∧
      evaluate (TangentSpace U y) l (fiberIntegralInDegree oqp ω' y) v = integralValue aqp η := by
  have hβ := hsmooth op P ω hw Vq.source
  have hw' := regularField_castDegree h Vqp.source
    (regularField_change_cotangent Vp.source Vqp.source hw)
  have eq := (Geo06.OrientedFiberIntegral.fiber_integral_spec oq Q _ hβ).1 y Gq v
  have eqp := (Geo06.OrientedFiberIntegral.fiber_integral_spec oqp R _ hw').1 y Gqp v
  obtain ⟨aq, α, haq, hα, hright⟩ := eq
  obtain ⟨aqp, η, haqp, hη, hleft⟩ := eqp
  exact ⟨aq, α, aqp, η, haq, haqp, hα, hη, hright, hleft⟩

open Specs.Geo06.OrientedSubmersionFubini
  (RespectsOrderedWedgeRaysValue integral_fiberIntegralType)
open Specs.Geo06.CompositeFiberContraction (composite_fiber_contractionType)

private theorem respects_ordered_wedge_rays
    {K L Q : Type u}
    [AddCommGroup K] [Module ℝ K] [AddCommGroup L] [Module ℝ L]
    [AddCommGroup Q] [Module ℝ Q] {r s t : ℕ}
    (i : K →ₗ[ℝ] L) (proj : L →ₗ[ℝ] Q) (h : s + r = t)
    (kernelRay : Module.Ray ℝ (⋀[ℝ]^r K))
    (quotientRay : Module.Ray ℝ (⋀[ℝ]^s Q))
    (totalRay : Module.Ray ℝ (⋀[ℝ]^t L))
    (orientation : ∃ (h' : s + r = t)
      (D : ((⋀[ℝ]^s Q) ⊗[ℝ] (⋀[ℝ]^r K)) ≃ₗ[ℝ] (⋀[ℝ]^(s + r) L)),
      IsOrderedDeterminant i proj D ∧
      ∀ v w, IsPositive quotientRay v → IsPositive kernelRay w →
        IsPositive totalRay (cast (congrArg (fun j => ↥(⋀[ℝ]^j L)) h') (D (v ⊗ₜ[ℝ] w)))) :
    RespectsOrderedWedgeRaysValue i proj h kernelRay quotientRay totalRay := by
  obtain ⟨_, D, hD, hpos⟩ := orientation
  intro v w lift scaleQ scaleK hlift hv hw
  have hpositive := hpos (scaleQ • exteriorPower.ιMulti ℝ s v)
    (scaleK • exteriorPower.ιMulti ℝ r w) hv hw
  rw [TensorProduct.smul_tmul_smul, map_smul, hD v w lift hlift] at hpositive
  exact hpositive

/-- Compare the two evaluations by applying scalar Fubini to the contracted
top form transported to the pullback over the intermediate fiber. -/
theorem fiber_integral_composition_conditional
    (pullback : pullback_fiber_submersionType.{u})
    (contract : composite_fiber_contractionType.{u})
    (fubini : integral_fiberIntegralType.{u})
    (hsmooth : fiber_integral_smoothType.{u}) :
    fiber_integral_compositionType.{u} := by
  intro m n d a b c E B C _ _ _ S T U p q hp hq hqp Vp Vq Vqp op oq oqp
    A hA P hU hqsub hqproper ps qs l ω hw y
  have Q := fiberSubmersion_of_boundaryless P.base_boundary hU hqsub hqproper
  have R := (composite_fiber_submersion_conditional hp hq P hU hqsub hqproper ps qs).2.1
  obtain ⟨b₀, _⟩ := qs y
  obtain ⟨x₀, _⟩ := ps b₀
  obtain ⟨hr, _, _, _⟩ := hA x₀
  let h : (l + (n - d)) + (m - n) = l + (m - d) :=
    (Nat.add_assoc _ _ _).trans (congrArg (l + ·) hr)
  refine ⟨h, ?_⟩
  obtain ⟨Gq⟩ := Geo06.OrientedFiberIntegral.fiber_geometry hq Q Vq y
  obtain ⟨Gqp⟩ := Geo06.OrientedFiberIntegral.fiber_geometry hqp R Vqp y
  obtain ⟨P', _, hP', hf, hg⟩ :=
    composite_fiber_pullback_conditional pullback op P ps y Gq Gqp P.base_boundary

  letI := Vp.space.topology
  letI := Vq.space.topology
  letI := Vqp.space.topology
  letI := A.pullback.space.topology
  have hrays : ∀ x : E, RespectsOrderedWedgeRaysValue (A.inclusion.linearMap x)
      (A.quotient.linearMap x) hr (op.val x) (oq.val (p x)) (oqp.val x) := by
    intro x
    exact respects_ordered_wedge_rays (r := m - n) (s := n - d) (t := m - d)
      (A.inclusion.linearMap x) (A.quotient.linearMap x) hr
      (op.val x) (oq.val (p x)) (oqp.val x) (hA x)

  letI := Vq.target.realization.space.topology
  letI := SmoothManifolds.ConstantRankBundles.finite_fiber Vq.target.realization.space.bundle y
  apply (Geo06.ExteriorAlgebra.alternating_interpretation (TangentSpace U y) l).injective
  apply AlternatingMap.ext
  intro v
  obtain ⟨aq, α, aqp, η, haq, haqp, hα, hη, heq, heqp⟩ :=
    composite_integral_evaluations hsmooth P Q R ω hw h Gq Gqp v
  have hc := contract (p := p) (q := q) (Vp := Vp) (Vq := Vq) (Vqp := Vqp)
    (op := op) (oq := oq) (oqp := oqp)
    P Q R ps qs y Gq Gqp P' hP' hf hg A.inclusion.linearMap A.quotient.linearMap
    A.inclusion_eq A.quotient_eq A.exact hr hrays (l := l) ω hw v aq α aqp η haq haqp hα hη
  have hcompare : integralValue aqp η = integralValue aq α := by
    obtain ⟨_, hTop, t, η', _, _, _, hcompactBase, hcompactTotal, _, hregular,
        htransport, horientation, hfield⟩ := hc
    letI := hcompactBase
    letI := hcompactTotal
    have hscalar := fubini (V := P'.vertical) P'.submersion P'.surjective
      hTop t aq P'.orientation horientation η' α hregular hfield
    exact htransport.symm.trans hscalar
  exact heqp.trans (hcompare.trans heq.symm)

end Geo06.FiberIntegralComposition

universe v8_closure_407243a92bb5688b_u0
theorem _root_.«Geo06».«FiberIntegralComposition».«composite_fiber_pullback» : _root_.«Specs».«Geo06».«FiberIntegralComposition».«composite_fiber_pullbackType».{v8_closure_407243a92bb5688b_u0} :=
  @_root_.«Geo06».«FiberIntegralComposition».«composite_fiber_pullback_conditional».{v8_closure_407243a92bb5688b_u0} (@_root_.«Geo06».«FiberIntegralBaseChange».«pullback_fiber_submersion».{v8_closure_407243a92bb5688b_u0})
theorem _root_.«Geo06».«FiberIntegralComposition».«composite_fiber_submersion» : _root_.«Specs».«Geo06».«FiberIntegralComposition».«composite_fiber_submersionType».{v8_closure_407243a92bb5688b_u0} :=
  @_root_.«Geo06».«FiberIntegralComposition».«composite_fiber_submersion_conditional».{v8_closure_407243a92bb5688b_u0}
theorem _root_.«Geo06».«FiberIntegralComposition».«composite_orientation» : _root_.«Specs».«Geo06».«FiberIntegralComposition».«composite_orientationType».{v8_closure_407243a92bb5688b_u0} :=
  @_root_.«Geo06».«FiberIntegralComposition».«composite_orientation_conditional».{v8_closure_407243a92bb5688b_u0} (@_root_.«Geo06».«CompositeVerticalOrientation».«composite_orientation».{v8_closure_407243a92bb5688b_u0})
theorem _root_.«Geo06».«FiberIntegralComposition».«composite_vertical_sequence» : _root_.«Specs».«Geo06».«FiberIntegralComposition».«composite_vertical_sequenceType».{v8_closure_407243a92bb5688b_u0} :=
  @_root_.«Geo06».«FiberIntegralComposition».«composite_vertical_sequence_conditional».{v8_closure_407243a92bb5688b_u0}
theorem _root_.«Geo06».«FiberIntegralComposition».«fiber_integral_composition» : _root_.«Specs».«Geo06».«FiberIntegralComposition».«fiber_integral_compositionType».{v8_closure_407243a92bb5688b_u0} :=
  @_root_.«Geo06».«FiberIntegralComposition».«fiber_integral_composition_conditional».{v8_closure_407243a92bb5688b_u0} (@_root_.«Geo06».«FiberIntegralBaseChange».«pullback_fiber_submersion».{v8_closure_407243a92bb5688b_u0}) (@_root_.«Geo06».«CompositeFiberContraction».«composite_fiber_contraction».{v8_closure_407243a92bb5688b_u0}) (@_root_.«Geo06».«OrientedSubmersionFubini».«integral_fiberIntegral».{v8_closure_407243a92bb5688b_u0}) (@_root_.«Geo06».«SmoothFiberIntegration».«fiber_integral_smooth».{v8_closure_407243a92bb5688b_u0})
theorem _root_.«Geo06».«FiberIntegralComposition».«fiber_integral_composition_below_rank» : _root_.«Specs».«Geo06».«FiberIntegralComposition».«fiber_integral_composition_below_rankType».{v8_closure_407243a92bb5688b_u0} :=
  @_root_.«Geo06».«FiberIntegralComposition».«fiber_integral_composition_below_rank_conditional».{v8_closure_407243a92bb5688b_u0}
theorem _root_.«Geo06».«FiberIntegralComposition».«ordered_determinant» : _root_.«Specs».«Geo06».«FiberIntegralComposition».«ordered_determinantType».{v8_closure_407243a92bb5688b_u0} :=
  @_root_.«Geo06».«FiberIntegralComposition».«ordered_determinant_conditional».{v8_closure_407243a92bb5688b_u0}
