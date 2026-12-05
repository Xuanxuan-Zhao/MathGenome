import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.BoundaryDegreeSum
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OutwardFirstOrientation
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedIntegration
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Degree.Properties

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProperMapDegree
/-! Stokes and integration over the connected components of the intrinsic boundary. -/

set_option autoImplicit false

namespace Geo06.BoundaryDegreeSum

open Specs.Geo06.BoundaryDegreeSum Specs.Geo06.ProperMapDegree
open SmoothManifolds hiding intrinsicBoundary IsSmoothMap
open SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BoundaryData SmoothManifolds.TangentData
  SmoothManifolds.CovectorData SmoothManifolds.BundleOperationsData
  SmoothManifolds.ExteriorData SmoothManifolds.ExteriorDerivativeData
  SmoothManifolds.FormPullbackData SmoothManifolds.OrientationData
  SmoothManifolds.OrientationProductData SmoothManifolds.LocalIntegrationData
  SmoothManifolds.DegreeComponentData SmoothManifolds.DegreeProperties
open Set

universe u

theorem boundary_degree_sum_conditional (degreeSpec : degree_specType.{u}) :
    boundary_degree_sumType.{u} := by
  classical
  intro n a b W N _ _ _ _ S T hT o r G hG
  obtain ⟨⟨B, hA, hmax, hB⟩, ho⟩ := Geo06.OutwardFirstOrientation.boundary_orientation S o
  obtain ⟨q, ⟨hq, _⟩, _⟩ := ho B hB
  let : T2Space N := T.topologicalManifold.hausdorff
  let : CompactSpace (intrinsicBoundary S) :=
    isCompact_iff_compactSpace.mp (Geo06.IntrinsicBoundary.isClosed_intrinsicBoundary S).isCompact
  let : Finite (ConnectedComponents (intrinsicBoundary S)) := finite_boundary_components S B
  let : Fintype (ConnectedComponents (intrinsicBoundary S)) := Fintype.ofFinite _
  let D : ∀ c : ConnectedComponents (intrinsicBoundary S), Geometry B q c :=
    fun c => Classical.choice (component_geometry B q c)
  let F : intrinsicBoundary S → N := G ∘ Subtype.val
  have hF : IsSmoothMap B T F :=
    manifoldContDiff_comp ⊤ _ _ _ S.smoothStructure.property.1.1 _ _ hB.1 hG
  have hprops := component_degree_hypotheses B T q D F hF
  let : ∀ c : ConnectedComponents (intrinsicBoundary S), CompactSpace (componentSet c) :=
    fun c => (hprops c).2.1
  have h (c : ConnectedComponents (intrinsicBoundary S)) : ComponentRestriction T (D c) G := by
    obtain ⟨hconn, hc, hb, hsm⟩ := hprops c
    refine ⟨hconn, hc, hb, hsm, fun K hK => ?_⟩
    have hcont : Continuous (fun p : componentSet c => G p.val.val) :=
      (continuous_iff_continuousAt.mpr (fun p => (hG p).1)).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    exact (hK.isClosed.preimage hcont).isCompact
  refine ⟨inferInstance, B, q, hA, hmax, hB, hq, D, h, ?_⟩
  let d (c : ConnectedComponents (intrinsicBoundary S)) : ℤ :=
    degreeValue (h c).boundaryless hT (D c).orientation r _ (h c).smooth (h c).proper
  change (∑ᶠ c, d c) = 0

  obtain ⟨A⟩ := BundleOperations.exists_cotangent T
  obtain ⟨H⟩ := ExteriorAlgebraResults.exists_formBundle A n
  obtain ⟨η, hη, _, hηone⟩ := DegreeForms.exists_unit_integral_form T hT r A H
    _ (Geo06.OrientedIntegration.integral_spec r)
    (Classical.choice (inferInstance : Nonempty N)) univ isOpen_univ (mem_univ _)
  let ω : Form H := ⟨η.field, hη⟩
  let L := differential S T G hG
  let R := differential B S Subtype.val hB.1
  let LF := differential B T F hF
  obtain ⟨β, hβ, hβzero⟩ := boundary_pullback_integral_zero S T B hB o q hq G hG L R
    (differential_spec S T G hG) (differential_spec B S Subtype.val hB.1)
    A H ω _ (Geo06.OrientedIntegration.integral_spec q)
  have hβF : β.field = pullbackField B T F LF η.field :=
    hβ.trans (FormPullbackResults.pullback_comp B S T Subtype.val G hB.1 hG R L LF
      (differential_spec B S Subtype.val hB.1) (differential_spec S T G hG)
      (differential_spec B T F hF) n η.field).symm

  have hforms (c : ConnectedComponents (intrinsicBoundary S)) :
      ∃ ξ : CompactTopForm (D c).manifold,
        ξ.field = pullbackField (D c).manifold B Subtype.val
          (fun p => ((D c).tangentEquiv p).toLinearMap) β.field ∧
        Specs.Geo06.OrientedIntegration.integralValue (D c).orientation ξ = (d c : ℝ) := by
    have hformula := (degreeSpec (D c).manifold T (h c).boundaryless hT
      (D c).orientation r _ (h c).smooth (h c).proper).1
    obtain ⟨ξ, hξ, hIξ⟩ := hformula A η
      (ExteriorDerivativeResults.smooth_regular A n H η.field ⊤ hη)
    refine ⟨ξ, ?_, by simpa only [hηone, mul_one] using hIξ⟩
    rw [hξ, hβF]
    exact FormPullbackResults.pullback_comp (D c).manifold B T Subtype.val F
      (D c).inclusion_smooth hF (fun p => ((D c).tangentEquiv p).toLinearMap) LF
      (differential (D c).manifold T _ (h c).smooth) (D c).tangent_differential
      (differential_spec B T F hF) (differential_spec (D c).manifold T _ (h c).smooth) n η.field
  choose ξ hξ hIξ using hforms

  have hpres (c : ConnectedComponents (intrinsicBoundary S)) (p : componentSet c) :
      orientationSign (D c).orientation q (D c).tangentEquiv p = true := by
    simp only [orientationSign, (D c).orientation_preserving p, ↓reduceIte]
  have hsplit := integral_component_sum B componentSet (fun c => (D c).isOpen)
    (fun c => (componentSet_nonempty c).to_subtype) componentSet_pairwiseDisjoint
    componentSet_cover.ge (fun c => (D c).manifold) (fun c => (D c).atlas_eq)
    (fun c => (D c).inclusion_smooth) (fun c => (D c).tangentEquiv)
    (fun c => (D c).tangent_differential) (fun c => (D c).orientation) q hpres _ _
    (fun c => Geo06.OrientedIntegration.integral_spec (D c).orientation)
    (Geo06.OrientedIntegration.integral_spec q) β ξ hξ
  have hsum : (∑ c, (d c : ℝ)) = 0 := by
    calc
      (∑ c, (d c : ℝ)) =
          ∑ c, Specs.Geo06.OrientedIntegration.integralValue (D c).orientation (ξ c) :=
        Finset.sum_congr rfl (fun c _ => (hIξ c).symm)
      _ = Specs.Geo06.OrientedIntegration.integralValue q β := hsplit.symm
      _ = 0 := hβzero
  rw [finsum_eq_sum_of_fintype]
  exact_mod_cast hsum

end Geo06.BoundaryDegreeSum

universe v8_closure_7b7e69d2f65d3754_u0
theorem _root_.«Geo06».«BoundaryDegreeSum».«boundary_degree_sum» : _root_.«Specs».«Geo06».«BoundaryDegreeSum».«boundary_degree_sumType».{v8_closure_7b7e69d2f65d3754_u0} :=
  @_root_.«Geo06».«BoundaryDegreeSum».«boundary_degree_sum_conditional».{v8_closure_7b7e69d2f65d3754_u0} (@_root_.«Geo06».«ProperMapDegree».«degree_spec».{v8_closure_7b7e69d2f65d3754_u0})
