import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.BundleCurvature
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LoopSets
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.CurvatureSpan
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Holonomy.CurvatureSpan

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.BundleData
  SmoothManifolds.BundleMetricData SmoothManifolds.TangentData
open Specs.Geo0702.Core.BundleCurvature (Tensor Represents)
open Specs.Geo0702.Holonomy.CurvatureSpan

open private fiberEquiv fiberEquiv_apply fiberEquiv_symm_apply
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws

universe u v w

abbrev generators : GeneratorsType.{u,v,w} := @generatorsValue
abbrev span : SpanType.{u,v,w} := @spanValue

variable {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

theorem basedTransportEquiv : TransportEquiv.{u,v,w} := by
  intro n r M _ S ι E _ _ _ B C p q a b γ
  let path := γ.val
  let s : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr path.ordered⟩
  let t : Set.Icc a b := ⟨b, Set.right_mem_Icc.mpr path.ordered⟩
  have hs : path s = p := γ.property.1
  have ht : path t = q := γ.property.2
  obtain ⟨L, hL, _⟩ := parallelTransportAt_linearEquiv C path s t
  change ∀ x, L x = parallelTransportAt C path s t x at hL
  refine ⟨((fiberEquiv hs).symm.trans L).trans (fiberEquiv ht), ?_⟩
  intro z
  change fiberEquiv ht (L ((fiberEquiv hs).symm z)) =
    fiberCast ht (parallelTransportAt C path s t (fiberCast hs.symm z))
  rw [fiberEquiv_apply, fiberEquiv_symm_apply, hL]

private theorem basedTransport_pairing (C : BundleConnection B) (g : EuclideanMetric B)
    (hC : IsMetricCompatible C g.form) {p q : M} {a b : ℝ}
    (γ : BasedPath S a b p q) (z w : E p) :
    g.form q (γ.parallelTransport C z) (γ.parallelTransport C w) = g.form p z w := by
  have cast_pairing {x y : M} (h : x = y) (v w : E x) :
      g.form y (fiberCast h v) (fiberCast h w) = g.form x v w := by
    cases h
    rfl
  let path := γ.val
  let s : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr path.ordered⟩
  let t : Set.Icc a b := ⟨b, Set.right_mem_Icc.mpr path.ordered⟩
  have hs : path s = p := γ.property.1
  have ht : path t = q := γ.property.2
  let x := fiberCast hs.symm z
  let y := fiberCast hs.symm w
  change g.form q (fiberCast ht (parallelTransportAt C path s t x))
    (fiberCast ht (parallelTransportAt C path s t y)) = g.form p z w
  exact (cast_pairing ht _ _).trans <|
    Eq.trans (parallelTransportAt_pairing C g.form g.smooth hC path s t x y)
      (cast_pairing hs.symm z w)

private def skewAdjointSubmodule {V : Type w} [AddCommGroup V] [Module ℝ V]
    (g : LinearMap.BilinForm ℝ V) : Submodule ℝ (V →ₗ[ℝ] V) where
  carrier := {A | ∀ z w, g (A z) w + g z (A w) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro A D hA hD z w
    change ∀ z w, g (A z) w + g z (A w) = 0 at hA
    change ∀ z w, g (D z) w + g z (D w) = 0 at hD
    simp only [LinearMap.add_apply, map_add, add_add_add_comm, hA, hD, add_zero]
  smul_mem' := by
    intro a A hA z w
    change ∀ z w, g (A z) w + g z (A w) = 0 at hA
    simp only [LinearMap.smul_apply, LinearMap.BilinForm.smul_left,
      LinearMap.BilinForm.smul_right, ← mul_add, hA, mul_zero]

theorem span_skew_adjoint : SpanSkewAdjoint.{u,v,w} := by
  intro n r M _ S ι E _ _ _ B C R g p hR hC
  apply show span C R p ≤ skewAdjointSubmodule (g.form p) from ?_
  apply Submodule.span_le.mpr
  rintro A ⟨q, a, b, γ, X, Y, P, hP, rfl⟩
  intro z w
  have hPair (x y : E p) : g.form q (P x) (P y) = g.form p x y := by
    change ∀ x, P x = γ.parallelTransport C x at hP
    simpa only [hP] using basedTransport_pairing C g hC γ x y
  simp only [← hPair, LinearEquiv.arrowCongr_apply, LinearEquiv.symm_symm,
    LinearEquiv.apply_symm_apply]
  exact BundleCurvature.skew_adjoint C R hR g.form
    (BundleCurvature.pairing_smooth_of_coordinates g.form g.smooth) hC q X Y (P z) (P w)

private theorem conjugate_generator_by_prefix (C : BundleConnection B) (R : Tensor B)
    {p : M} {c d : ℝ} (loop : BasedLoop S c d p) (L : E p ≃ₗ[ℝ] E p)
    (hL : ∀ z, L z = loop.parallelTransport C z)
    {A : E p →ₗ[ℝ] E p} (hA : A ∈ generators C R p) :
    L.symm.arrowCongr L.symm A ∈ generators C R p := by
  obtain ⟨q, a, b, γ, X, Y, P, hP, rfl⟩ := hA
  refine ⟨q, 0, 1, loop.concat γ, X, Y, L.trans P, ?_, ?_⟩
  · intro z
    change P (L z) = (loop.concat γ).parallelTransport C z
    rw [BasedPath.parallelTransport_concat, ← hL]
    exact hP _
  · ext z
    rfl

theorem span_conj_invariant : SpanConjInvariant.{u,v,w} := by
  intro n r M _ S ι E _ _ _ B _ C R g hC p H hH
  let L : E p ≃ₗ[ℝ] E p := H
  change (span C R p).map (L.arrowCongr L).toLinearMap = span C R p
  obtain ⟨c, d, loop, hL⟩ := hH
  change ∀ z, L z = loop.parallelTransport C z at hL
  have hRev (z : E p) : L.symm z = loop.reverse.parallelTransport C z := by
    have h := (BasedPath.parallelTransport_reverse C loop).1 (L.symm z)
    rw [← hL, LinearEquiv.apply_symm_apply] at h
    exact h.symm
  have hImage : (L.arrowCongr L : (E p →ₗ[ℝ] E p) ≃ₗ[ℝ] (E p →ₗ[ℝ] E p)) ''
      generators C R p = generators C R p := by
    ext A
    constructor
    · rintro ⟨D, hD, rfl⟩
      exact conjugate_generator_by_prefix C R loop.reverse L.symm hRev hD
    · intro hA
      refine ⟨L.symm.arrowCongr L.symm A, conjugate_generator_by_prefix C R loop L hL hA, ?_⟩
      ext z
      simp
  change (Submodule.span ℝ (generators C R p)).map (L.arrowCongr L).toLinearMap =
    Submodule.span ℝ (generators C R p)
  rw [Submodule.map_span]
  exact congrArg (Submodule.span ℝ) hImage

theorem orthonormal_frame_span : OrthonormalFrameSpan.{u,v,w} := by
  intro n r M _ S ι E _ _ _ B C R g p hR hC F hF
  constructor
  · change (Submodule.span ℝ (generators C R p)).map _ = _
    rw [Submodule.map_span]
    congr 1
    ext A
    constructor
    · rintro ⟨D, ⟨q, a, b, γ, X, Y, P, hP, rfl⟩, rfl⟩
      exact ⟨q, a, b, γ, X, Y, P, hP, rfl⟩
    · rintro ⟨q, a, b, γ, X, Y, P, hP, rfl⟩
      exact ⟨P.symm.arrowCongr P.symm (R.val q X Y), ⟨q, a, b, γ, X, Y, P, hP, rfl⟩, rfl⟩
  · intro A hA z w
    obtain ⟨D, hD, rfl⟩ := Submodule.mem_map.mp hA
    simp only [← hF, LinearEquiv.coe_coe, LinearEquiv.arrowCongr_apply,
      LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
    exact span_skew_adjoint C R g p hR hC D hD (F z) (F w)

theorem orthonormal_frame_invariant : OrthonormalFrameInvariant.{u,v,w} := by
  intro n r M _ S ι E _ _ _ B _ C R g hC p F _ H hH
  let L : E p ≃ₗ[ℝ] E p := H
  let J := F.trans (L.trans F.symm)
  let coord : (E p →ₗ[ℝ] E p) →ₗ[ℝ] (Euclidean r →ₗ[ℝ] Euclidean r) :=
    (F.symm.arrowCongr F.symm).toLinearMap
  change ((span C R p).map coord).map (J.arrowCongr J).toLinearMap = _
  have hCommute : (J.arrowCongr J).toLinearMap.comp coord =
      coord.comp (L.arrowCongr L).toLinearMap := by
    ext A z
    simp [J, coord]
  rw [← Submodule.map_comp, hCommute, Submodule.map_comp,
    span_conj_invariant C R g hC p H hH]

end Geo0702.Holonomy.CurvatureSpan
