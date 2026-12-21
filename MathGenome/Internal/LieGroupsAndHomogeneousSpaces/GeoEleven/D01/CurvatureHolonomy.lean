import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CurvatureHolonomy
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.HolonomyTangent
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ParallelCurvatureTransport
import Batteries.Tactic.OpenPrivate

open scoped ContDiff Manifold

namespace GeoEleven.CurvatureHolonomy

open Specs.GeoEleven.CurvatureHolonomy
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.CurvatureDefs
open Specs.GeoEleven.HolonomyDefs Specs.GeoEleven.TransportedCurvatureSpan
open Specs.Geo0702.Core.Geodesics (leviCivitaConnectionValue)
open Specs.Geo0702.Core.TransportData (basedTransportValue)
open Specs.Geo0702.Holonomy.PartnerData (riemannianCurvatureValue)

open private sameFiberComparison sameMetric from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.TransportedCurvatureSpan

private def constantSubdivision : PathSubdivision (0 : ℝ) 0 where
  count := 0
  node := fun _ => 0
  strictMono_node := by
    intro i j hij
    exact (hij.ne (Subsingleton.elim (α := Fin 1) i j)).elim
  first := rfl
  last := rfl

private def constantPath {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (p : M) :
    BasedSmoothPathValue 𝓘(ℝ, E) 0 0 p p :=
  ⟨{ curve := fun _ => p
     ordered := le_rfl
     continuousOn := continuousOn_const
     smoothPieces := ⟨constantSubdivision, fun i => Fin.elim0 i⟩ }, rfl, rfl⟩

theorem span_eq_pointwise : span_eq_pointwiseType := by
  intro E M _ _ _ _ _ _ _ _ g C hC R hrep hparallel p
  obtain ⟨e⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) e
  obtain ⟨L, m, hL, hm, hTo, _, hT, _⟩ := HolonomyTransportBridge.comparison hS
  obtain ⟨L', _, _, m', hL', _, _, hm', _, hCurv⟩ := GenomeCurvature.comparison e S hS
  have hFiber := sameFiberComparison hL' hL
  subst L'
  have hMetric : m' g = m g := by
    apply sameMetric
    funext q
    ext x y
    obtain ⟨v, rfl⟩ := (L q).surjective x
    obtain ⟨w, rfl⟩ := (L q).surjective y
    exact ((hm' g) q v w).trans ((hm g) q v w).symm
  obtain ⟨R', hR'⟩ := hCurv g C hC
  have hR := hR'.unique R hrep
  subst R'
  have hCompare (q : M) (x y z : TangentSpace 𝓘(ℝ, E) q) :
      L q (R.val q x y z) =
        (riemannianCurvatureValue (m g)).val q (L q x) (L q y) (L q z) := by
    simpa only [hMetric] using hR'.curvature q x y z
  have hParallel := hR'.parallel.mp hparallel
  rw [hMetric] at hParallel
  unfold spanValue
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨q, a, b, γ, x, y, P, hP, rfl⟩
    obtain ⟨η, hη⟩ := hTo γ
    have hTransport (v : TangentSpace 𝓘(ℝ, E) p) :
        basedTransportValue (leviCivitaConnectionValue (m g)) η (L p v) = L q (P v) :=
      (hT g C hC γ η hη v (P v)).mp (hP v)
    have hIntertwines (u v w : TangentSpace 𝓘(ℝ, E) p) :
        P (R.val p u v w) = R.val q (P u) (P v) (P w) := by
      apply (L q).injective
      rw [← hTransport, hCompare, hCompare, ← hTransport u, ← hTransport v, ← hTransport w]
      exact (ParallelCurvatureTransport.based (m g) hParallel η).1 _ _ _
    apply Submodule.subset_span
    refine ⟨P.symm x, P.symm y, ?_⟩
    apply LinearMap.ext
    intro w
    apply P.injective
    simpa only [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_symm,
      LinearEquiv.apply_symm_apply] using (hIntertwines (P.symm x) (P.symm y) w).symm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, y, rfl⟩
    apply Submodule.subset_span
    refine ⟨p, 0, 0, constantPath p, x, y, LinearEquiv.refl ℝ _, ?_, ?_⟩
    · intro v
      exact ⟨constantSubdivision, fun _ => v, fun i => Fin.elim0 i, rfl, rfl⟩
    · rfl

theorem holonomyInvariant_iff_curvature_stable : holonomyInvariant_iff_curvature_stableType := by
  intro E M _ _ _ _ _ _ _ _ _ g C hC R hrep hparallel p W
  have hHol := HolonomyTangent.holonomyInvariant_iff_span_stable
    (E := E) (M := M) g C hC R hrep p W
  have hSpan := span_eq_pointwise (E := E) (M := M) g C hC R hrep hparallel p
  rw [hHol, hSpan]
  constructor
  · intro h x y
    exact h (R.val p x y) (Submodule.subset_span ⟨x, y, rfl⟩)
  · intro h A hA
    induction hA using Submodule.span_induction with
    | mem B hB =>
      obtain ⟨x, y, rfl⟩ := hB
      exact h x y
    | zero =>
      intro w _
      simpa only [LinearMap.zero_apply] using W.zero_mem
    | add B D _ _ hB hD =>
      intro w hw
      exact W.add_mem (hB w hw) (hD w hw)
    | smul c B _ hB =>
      intro w hw
      exact W.smul_mem c (hB w hw)

end GeoEleven.CurvatureHolonomy
