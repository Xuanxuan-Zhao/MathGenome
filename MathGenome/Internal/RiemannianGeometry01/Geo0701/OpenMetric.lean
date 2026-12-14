import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.OpenMetric
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0101
import MathGenome.Internal.RiemannianGeometry01.Geo0701.OpenIsometry
import MathGenome.Internal.RiemannianGeometry01.Geo0701.OpenIsometryDerivative
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.LocalSpaceFormDevelopment

set_option autoImplicit false

namespace Geo0701.OpenMetric

open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
  SmoothManifolds.DifferentialData
open P202.MetricData P202.Geometry.KillingHopf.Transport
open Specs.OpenMetric

universe u v

theorem restrictedMetric_exists : restrictedMetric_existsType.{u} := by
  classical
  intro n M _ S g U hU
  obtain ⟨R, hAtlas, hStructure, hi⟩ := SmoothManifolds.exists_openSubset_smoothManifold S U hU
  choose E hE using
    SmoothManifolds.OrientedTopDegreeResults.LocalTransport.open_inclusion_differential_equiv
      S U hU R hStructure hi
  have hImm : SmoothManifolds.MapClassData.IsImmersion R S Subtype.val := fun p =>
    (SmoothManifolds.MapClasses.smooth_tangent_invariants R S Subtype.val hi p
      (E p).toLinearMap (hE p)).2.1.mpr (E p).injective
  obtain ⟨gR, hgR⟩ := C0101.metric_distance.2.1 R S Subtype.val hi hImm g
  have hPull p a b : pairing gR p a b = pairing g p.val (E p a) (E p b) := by
    have hEq := (SmoothManifolds.differential_exists R S Subtype.val hi p).unique
      (SmoothManifolds.differential_spec R S Subtype.val hi p) (hE p)
    simpa only [hEq, LinearEquiv.coe_coe] using hgR p a b
  refine ⟨⟨R, hAtlas, hStructure, gR, E, hE, hPull, ⟨⟨hi, ?_⟩, ?_⟩⟩⟩
  · intro p
    exact P202.Geometry.LocalSpaceFormDevelopment.inverse_germ_of_bijective_differential
      Subtype.val p (hi p) (E p).toLinearMap (hE p) (E p).bijective
  · exact ⟨fun p => (E p).toLinearMap, hE, fun p a b => (hPull p a b).symm⟩

section Restriction

variable {n : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
  {g : RiemannianMetric S} {h : RiemannianMetric T}
  {U : Set M} {V : Set N} {hU : IsOpen U} {hV : IsOpen V}

private theorem restrictMap_smooth (R : RestrictedMetric g U hU)
    (Q : RestrictedMetric h V hV) (f : M → N) (hm : Set.MapsTo f U V)
    (hf : ∀ p ∈ U, ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val f p) :
    IsSmoothMap R.manifold Q.manifold (fun p : U => (⟨f p.val, hm p.property⟩ : V)) := by
  let F : U → V := fun p => ⟨f p.val, hm p.property⟩
  intro p
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p.val
  obtain ⟨d, hd, hfp⟩ := T.smoothStructure.property.1.1 (f p.val)
  let eU := e.subtypeRestr (s := ⟨U, hU⟩) ⟨p⟩
  let dV := d.subtypeRestr (s := ⟨V, hV⟩) ⟨F p⟩
  have heU : eU ∈ R.manifold.smoothStructure.val := by
    rw [R.restrictedStructure]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas ⊤ _ S.smoothStructure.property.1 U hU)
      ⟨⟨p⟩, e, he, rfl⟩
  have hdV : dV ∈ Q.manifold.smoothStructure.val := by
    rw [Q.restrictedStructure]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas ⊤ _ T.smoothStructure.property.1 V hV)
      ⟨⟨F p⟩, d, hd, rfl⟩
  have hfAt := hf p.val p.property
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
    R.manifold.smoothStructure.property.1 Q.manifold.smoothStructure.property.1 F p).mpr
  have hcont : ContinuousAt F p :=
    tendsto_subtype_rng.mpr (hfAt.1.comp continuousAt_subtype_val)
  refine ⟨hcont, eU, heU, dV, hdV, ?_, ?_, ?_⟩
  · simpa only [eU, OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage] using hp
  · simpa only [dV, OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage] using hfp
  · exact SmoothManifolds.LocalCoordinateExtension.precomp (h := Subtype.val)
      (hfAt.2 e he d hd hp hfp) continuousAt_subtype_val rfl

private theorem restrictMap_differential (R : RestrictedMetric g U hU)
    (Q : RestrictedMetric h V hV) (f : M → N) (hm : Set.MapsTo f U V)
    (hf : ∀ p ∈ U, ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val f p ∧
      ∃ L : TangentSpace S p →ₗ[ℝ] TangentSpace T (f p),
        CrossDifferential S T f p L ∧
          ∀ a b, pairing h (f p) (L a) (L b) = pairing g p a b) :
    let F : U → V := fun p => ⟨f p.val, hm p.property⟩
    ∀ p, ∃ K : TangentSpace R.manifold p →ₗ[ℝ] TangentSpace Q.manifold (F p),
      CrossDifferential R.manifold Q.manifold F p K ∧
      (∀ a b, pairing Q.metric (F p) (K a) (K b) = pairing R.metric p a b) ∧
      ∀ L, CrossDifferential S T f p.val L →
        (Q.inclusion (F p)).toLinearMap.comp K = L.comp (R.inclusion p).toLinearMap := by
  intro F p
  have hfAt := hf p.val p.property
  have hF := restrictMap_smooth R Q f hm (fun x hx => (hf x hx).1)
  obtain ⟨K, hK, _⟩ := crossDifferentialAt_existsUnique
    (S := R.manifold) (T := Q.manifold) F p (hF p)
  have hSquare (L : TangentSpace S p.val →ₗ[ℝ] TangentSpace T (f p.val))
      (hL : CrossDifferential S T f p.val L) :
      (Q.inclusion (F p)).toLinearMap.comp K = L.comp (R.inclusion p).toLinearMap := by
    have hiQ : IsSmoothMap Q.manifold T Subtype.val := Q.localIsometry.1.1
    have hiR : IsSmoothMap R.manifold S Subtype.val := R.localIsometry.1.1
    have hComposite : ManifoldSmoothAt R.manifold.smoothStructure.val T.smoothStructure.val
        (f ∘ Subtype.val) p :=
      SmoothManifolds.manifoldContDiffAt_comp S.smoothStructure.property.1.1 (hiR p) hfAt.1
    have hLeft : CrossDifferential R.manifold T (f ∘ Subtype.val) p
        ((Q.inclusion (F p)).toLinearMap.comp K) :=
      crossDifferentialAt_comp (S := R.manifold) (T := Q.manifold) (U := T)
        F Subtype.val p (hiQ (F p)) K (Q.inclusion (F p)).toLinearMap
        hK (Q.inclusionDifferential (F p))
    have hRight : CrossDifferential R.manifold T (f ∘ Subtype.val) p
        (L.comp (R.inclusion p).toLinearMap) :=
      crossDifferentialAt_comp (S := R.manifold) (T := S) (U := T)
        Subtype.val f p hfAt.1 (R.inclusion p).toLinearMap L (R.inclusionDifferential p) hL
    exact (crossDifferentialAt_existsUnique (S := R.manifold) (T := T)
      (f ∘ Subtype.val) p hComposite).unique hLeft hRight
  obtain ⟨L, hL, hmetric⟩ := hfAt.2
  refine ⟨K, hK, ?_, hSquare⟩
  intro a b
  have hApply (z : TangentSpace R.manifold p) :
      Q.inclusion (F p) (K z) = L (R.inclusion p z) :=
    LinearMap.congr_fun (hSquare L hL) z
  rw [Q.pullback, R.pullback, hApply a, hApply b]
  exact hmetric (R.inclusion p a) (R.inclusion p b)

end Restriction

theorem restrictOpenIsometry : restrictOpenIsometryType.{u, v} := by
  intro n M N _ _ S T g h U V f j hf R Q
  obtain ⟨_, _, hfMaps, hjMaps, hleft, hright, hforward, hbackward⟩ := hf
  exact ⟨fun p => Subtype.ext (hleft p.property),
    fun q => Subtype.ext (hright q.property),
    restrictMap_smooth R Q f hfMaps (fun p hp => (hforward p hp).1),
    restrictMap_smooth Q R j hjMaps (fun q hq => (hbackward q hq).1),
    restrictMap_differential R Q f hfMaps hforward,
    restrictMap_differential Q R j hjMaps hbackward⟩

end Geo0701.OpenMetric
