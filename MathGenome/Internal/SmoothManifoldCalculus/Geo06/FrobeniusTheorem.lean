import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FrobeniusTheorem
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.MaximalIntegralLeaves
import Batteries.Tactic.OpenPrivate

/-! The Frobenius theorem for the shared class of integral immersions. -/

set_option autoImplicit false

namespace Geo06.FrobeniusTheorem

open _root_.SmoothManifolds (transportAtlas)
open _root_.SmoothManifolds.DistributionData _root_.SmoothManifolds.LeafData Set
open Specs.Geo06.FrobeniusTheorem (frobeniusType)
open Specs.Geo06.DistributionInvolutivity (HasIntegralImmersionThrough)
open Geo06.DistributionInvolutivity (ideal_test integral_immersions_involutive)
open Geo06.FrobeniusCoordinates (adapted_coordinates integral_immersions_through integral_slices)
open Geo06.MaximalIntegralLeaves (global_leaves maximal_leaf_sets unique_leaf_structure empty_factor)
open private transport_integral from MathGenome.Internal.SmoothManifoldCalculus.Geo06.MaximalIntegralLeaves

universe u v

/-- Local Frobenius, the exterior ideal criterion, and the universal property
of the intrinsic maximal leaves. -/
theorem frobenius : frobeniusType.{u,v} := by
  intro n k M _ S C D B
  have adapted := adapted_coordinates D
  have through (hD : IsInvolutive D) (p : M) :
      HasIntegralImmersionThrough.{u,max u v} D p := by
    obtain ⟨N, t, a, E, f, x, hf, hx⟩ := integral_immersions_through D (adapted.mp hD) p
    let := t
    let h : N ≃ₜ ULift.{v,u} N := Homeomorph.ulift.symm
    exact ⟨ULift.{v,u} N, inferInstance, a, transportAtlas h E, f ∘ h.symm, h x,
      transport_integral D hf h, (congrArg f (h.symm_apply_apply x)).trans hx⟩
  refine ⟨adapted, ⟨through, integral_immersions_involutive D⟩, ideal_test D B, fun hD => ?_⟩
  refine ⟨integral_slices D, ?_⟩
  obtain ⟨A, hA, hcover, hpartition, hleaves⟩ := global_leaves.{u,v} D (adapted.mp hD)
  refine ⟨A, hA, hcover, hpartition, maximal_leaf_sets.{u,v} D A hA, ?_, ?_⟩
  · intro N _ _ a E f hf
    obtain ⟨x⟩ := (inferInstance : Nonempty N)
    obtain ⟨T, _, _, _, _, hfactor⟩ := hleaves (f x)
    obtain ⟨g, hg, _⟩ := hfactor f hf x (hcover (f x))
    have himage : range f ⊆ leafSet A k (f x) := by
      rintro _ ⟨y, rfl⟩
      exact (hg.1 y) ▸ (g y).property
    refine ⟨leafSet A k (f x), ⟨⟨f x, rfl⟩, himage⟩, ?_⟩
    rintro L ⟨⟨p, rfl⟩, hL⟩
    rcases hpartition p (f x) with heq | hdisj
    · exact heq
    · exact (disjoint_left.mp hdisj (hL ⟨x, rfl⟩) (hcover (f x))).elim
  · intro p
    obtain ⟨T, hconnected, hbasis, hcharts, hinc, hfactor⟩ := hleaves p
    exact ⟨T, hconnected, hbasis, hcharts, hinc, hfactor,
      unique_leaf_structure D A hA p T hcharts hinc, empty_factor.{u,v} A p T⟩

end Geo06.FrobeniusTheorem
