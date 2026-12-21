import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.GlobalReflections
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GlobalSymmetryDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IsometryRigidity
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.LengthDistance
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.LocalReflectionCriterion
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.CartanAmbroseHicks
import Batteries.Tactic.OpenPrivate

open Set
open scoped ContDiff Manifold
open SmoothManifolds.ModelData

namespace GeoEleven.GlobalReflections

open Specs.GeoEleven.GlobalReflections Specs.GeoEleven.GenomeMetrics
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.CurvatureDefs Specs.GeoEleven.GeodesicDefs
open Specs.GeoEleven.RiemannianDefs Specs.GeoEleven.LeviCivitaBasic Specs.GeoEleven.NormalCoordinates

open private differential_compare from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.LocalReflectionCriterion
open private map_expAt from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IsometryRigidity

universe u v

theorem localCriterion : localCriterionType.{u, v} := LocalReflectionCriterion.criterion

section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "I" => 𝓘(ℝ, E)

private theorem negativeDerivative {n : ℕ} {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M}
    (L : FiberComparison E S) {p q : M} (hp : q = p) (A : E →L[ℝ] E)
    (hA : ∀ v : TangentSpace I p, L q (A v) =
      (P202.ExponentialJacobiData.castTangent S hp).symm ((-1 : ℝ) • L p v)) :
    A = -ContinuousLinearMap.id ℝ E := by
  subst q
  apply ContinuousLinearMap.ext
  intro v
  apply (L p).injective
  change L p (A v) = L p (-(show TangentSpace I p from v))
  rw [map_neg, ← neg_one_smul ℝ (L p v)]
  exact hA v

private theorem center_compare {n : ℕ} {a : E ≃L[ℝ] Euclidean n}
    {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M} (hS : GenomeAtlas.Matches a S)
    (L : FiberComparison E S) (hL : ∀ p, GenomeTangent.Evaluates p (L p))
    {g : RiemannianMetricData (M := M) I} (s : RiemannianIsometryValue g g) (p : M)
    (hcenter : Specs.Geo0702.Holonomy.Reflection.HasReflectionCenterValue (S := S) s.val p) :
    IsPointSymmetry g p s := by
  obtain ⟨hp, hd⟩ := hcenter
  have hs := (GenomeAtlas.smoothMaps hS hS (⇑s.val)).1.mp s.val.contMDiff
  have hsAt : SmoothManifolds.MapData.ManifoldSmoothAt
      S.smoothStructure.val S.smoothStructure.val (⇑s.val) p := hs p
  have hcomp := differential_compare hS L hL (s.val.contMDiff p) hsAt hd
  have hneg (w : TangentSpace I p) :
      L (s.val p) (mfderiv I I s.val p w) =
        (P202.ExponentialJacobiData.castTangent S hp).symm ((-1 : ℝ) • L p w) :=
    (hcomp w).symm
  refine ⟨hp, ?_⟩
  change (show E →L[ℝ] E from mfderiv I I s.val p) = -ContinuousLinearMap.id ℝ E
  exact negativeDerivative L hp _ hneg

private theorem derivative_at_center {g : RiemannianMetricData (M := M) I} {p : M}
    {s : RiemannianIsometryValue g g} (hs : IsPointSymmetry g p s) :
    s.val p = p ∧
      (show E →L[ℝ] E from mfderiv I I s.val p) = -ContinuousLinearMap.id ℝ E := by
  obtain ⟨hp, hd⟩ := hs
  exact ⟨hp, hd⟩

variable [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M]

private theorem agrees_on_normal_ball {g : RiemannianMetricData (M := M) I}
    {C : AffineConnectionValue (M := M) I} (hC : IsLeviCivitaValue g C)
    {p : M} {s : RiemannianIsometryValue g g} (hs : IsPointSymmetry g p s)
    (r : ℝ) (b : PartialDiffeomorph I I E M ∞) (hsource : b.source = tangentBall g p r)
    (hb : ∀ v ∈ b.source, (tangentSpaceCastModel I p).symm v ∈ geodesicExpDomainValue C p ∧
      b v = expAt C p ((tangentSpaceCastModel I p).symm v)) :
    ∀ v ∈ b.source, s.val (b v) = b (-v) := by
  intro v hv
  have hvneg : -v ∈ b.source := by
    rw [hsource] at hv ⊢
    simpa [tangentBall, map_neg] using hv
  obtain ⟨hp, hd⟩ := derivative_at_center hs
  obtain ⟨hvdom, he⟩ := hb v hv
  let w := (tangentSpaceCastModel I p).symm v
  have hmap := map_expAt hC s p w hvdom
  have hw : (show E from mfderiv I I s.val p w) = -w :=
    congrArg (fun D : E →L[ℝ] E => D w) hd
  calc
    s.val (b v) = s.val (expAt C p w) := congrArg s.val he
    _ = expAt C (s.val p) (mfderiv I I s.val p w) := hmap.symm
    _ = expAt C p (-w) := congrArg₂ (fun (q : M) (z : E) => expAt C q z) hp hw
    _ = b (-v) := by simpa only [map_neg, w] using (hb (-v) hvneg).2.symm

end

set_option maxHeartbeats 1000000 in
theorem globalExtension : globalExtensionType := by
  intro E M _ _ _ _ _ _ _ _ _ g C R hC hR hcomplete hparallel p
  obtain ⟨a⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) a
  obtain ⟨L, F, _, e, hL, _, _, he, _, hComp⟩ := GenomeCurvature.comparison a S hS
  obtain ⟨R', hR'⟩ := hComp g C hC
  have hparallel' := hR'.parallel.mp ((hR'.unique R hR) ▸ hparallel)
  have hcomplete' := (LengthDistance.complete_iff hS L hL g (e g) (he g)).mp hcomplete
  obtain ⟨t, ht, _⟩ :=
    Geo0702.Holonomy.parallelCurvature_globalReflections (e g) hcomplete' hparallel' p
  have hiso := ht.1.1
  have hcenter := ht.1.2.1
  obtain ⟨s, hst⟩ :=
    (GenomeMetrics.isometry a a S S hS hS L L hL hL g (e g) (he g) g (e g) (he g)
      t.toEquiv).mpr
      ⟨t.contDiff_toFun, t.contDiff_invFun,
        ⟨_, SmoothManifolds.differential_spec S S t.toEquiv t.contDiff_toFun, hiso⟩⟩
  have hfun : (⇑s.val : M → M) = ⇑t.toEquiv := congrArg (fun f : M ≃ M => ⇑f) hst
  have hs := center_compare hS L hL s p (hfun.symm ▸ hcenter)
  refine ⟨s, ⟨hs, fun r b _ => agrees_on_normal_ball hC hs r b⟩, ?_⟩
  rintro k ⟨hk, _⟩
  obtain ⟨hkp, hkd⟩ := derivative_at_center hk
  obtain ⟨hsp, hsd⟩ := derivative_at_center hs
  exact IsometryRigidity.eqOfFirstJet g k s p (hkp.trans hsp.symm) (hkd.trans hsd.symm)

end GeoEleven.GlobalReflections
