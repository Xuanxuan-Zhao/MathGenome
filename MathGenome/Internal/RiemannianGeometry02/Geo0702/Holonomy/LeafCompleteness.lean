import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LocalProduct
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ParallelCriterion
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.UniversalCover
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Complete
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LeafCompleteness

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

noncomputable section

namespace Geo0702.Holonomy.LeafCompleteness

open Set Filter
open scoped Topology
open SmoothManifolds (differential differential_spec differential_exists)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.LeafData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData P202.MetricData P202.LeviCivitaData
open P202.Geometry.GeodesicCriticalityCorners
open Specs.Geo0702.Holonomy.SplittingLeaves
open Specs.Geo0702.Holonomy.LeafCompleteness
open Geo0701.Specs.UniversalDeck (Total projection)

universe u

open private parallel_mem_on_segment from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ParallelCriterion

theorem ambientGeodesic_tangent : AmbientGeodesicTangency.{u} := by
  intro n k M _ _ S g E hE hc w hw t
  let F := riemannianGeodesicFamily g
  have hmax := riemannianGeodesicFamily_spec g w
  have hfull := complete_geodesicDomain g hc w
  let a := min 0 t
  let b := max 0 t
  have hsub : Icc a b ⊆ (F.interval w).carrier := by
    rw [hfull]
    exact subset_univ _
  have hsmooth := geodesic_position_smoothCurveOn (leviCivitaConnection g)
    (F.interval w) (F.curve w) hmax.2.2.1 hsub
  have hc1 : P202.CurveData.CoordinateC1On S (fun s => (F.curve w s).1) (Icc a b) := by
    intro s hs
    obtain ⟨e, he, hp, x, hx, heq, hgerm⟩ := hsmooth.2 s hs
    exact ⟨e, he, hp, x, hx.of_le (by simp), heq, hgerm⟩
  have hparallel := parallel_mem_on_segment (leviCivitaConnection g) E hE
    (min_le_max (a := 0) (b := t)) hsmooth.1 hc1 (fun s => (F.curve w s).2)
    (fun s hs => P202.Geometry.SecondVariation.hasCovariantDerivativeWithinAt_mono
      (leviCivitaConnection g) (hmax.2.2.1 s (hsub hs)).2 (subset_univ _))
    (s := 0) (show 0 ∈ Icc a b from ⟨min_le_left _ _, le_max_left _ _⟩)
    (show (F.curve w 0).2 ∈ E.fiber (F.curve w 0).1 by
      rw [hmax.2.1]
      exact hw)
  exact hparallel t ⟨min_le_right _ _, le_max_right _ _⟩

theorem universalCover_complete : UniversalCoverComplete.{u} := by
  intro k N _ _ T h b hh
  obtain ⟨hsc, hsurj, _, V, hV, ha, _⟩ := UniversalCover.smoothCover T b
  letI : SimplyConnectedSpace (Total b) := hsc
  have hp := (smoothCovering_iff V T (projection b)).mpr ⟨hsurj, hV⟩
  obtain ⟨j, hj, hmetric, hcomp⟩ :=
    coveringComplete V T (projection b) hp h ((componentwiseComplete_iff h).mpr hh)
  exact ⟨hsc, V, hp, j, ha, hj, (fun x v w => (hmetric x v w).symm), (componentwiseComplete_iff j).mp hcomp⟩

section Lift

variable {n k : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold k .euclidean N}

private def mapPhase (f : N → M) (hf : IsSmoothMap T S f) (w : Phase T) : Phase S :=
  ⟨f w.1, differential T S f hf w.1 w.2⟩

private theorem affineCurve_one (q : ℝ → Phase S) (b : ℝ) :
    affineCurve S q 1 b = fun t => q (t + b) := by
  funext t
  simp [affineCurve]

/-- Start a leaf geodesic at time τ, and compare its ambient image to the
prescribed ambient geodesic by uniqueness at τ. -/
private theorem local_geodesic_lift (g : RiemannianMetric S) (h : RiemannianMetric T)
    (E : BundleData.SmoothSubbundle (tangentBundle S) k)
    (hE : BundleData.IsParallelSubbundle (leviCivitaConnection g) E)
    (f : N → M) (hf : IsSmoothMap T S f)
    (hRan : ∀ p, LinearMap.range (differential T S f hf p) = E.fiber (f p))
    (hm : IsMetricPreserving h g f (differential T S f hf))
    (q : ℝ → Phase S) (hq : IsGeodesicOn S (leviCivitaConnection g) univ q)
    (τ : ℝ) (w : Phase T) (hw : mapPhase f hf w = q τ) :
    ∃ (J : Set ℝ) (r : ℝ → Phase T), IsOpen J ∧ τ ∈ J ∧
      IsGeodesicOn T (leviCivitaConnection h) J r ∧
      ∀ t ∈ J, mapPhase f hf (r t) = q t := by
  let F := riemannianGeodesicFamily h
  let I := F.interval w
  let z := F.curve w
  have hz := riemannianGeodesicFamily_spec h w
  have hmap : IsGeodesicOn S (leviCivitaConnection g) I.carrier
      (fun t => mapPhase f hf (z t)) :=
    LocalProduct.leaves_totally_geodesic g h (leviCivitaConnection g)
      (leviCivitaConnection h) E f hf (leviCivitaConnection_spec g)
      (leviCivitaConnection_spec h) hE hRan hm I.carrier I.isOpen z hz.2.2.1
  have hshift : IsGeodesicOn S (leviCivitaConnection g) univ (fun t => q (t + τ)) := by
    simpa only [affineDomain, affineCurve_one, mem_univ, ofPred_true] using
      (Geo0701.C0105.affine_geodesic S (leviCivitaConnection g) univ q 1 τ hq)
  have hz0 : z 0 = w := hz.2.1
  have heq := P202.Geometry.GeodesicIVP.overlap_unique S (leviCivitaConnection g)
    I D13Unified.OpenTimeInterval.whole (fun t => mapPhase f hf (z t))
    (fun t => q (t + τ)) hmap hshift 0 ⟨hz.1, mem_univ _⟩
    (by simpa only [hz0, zero_add] using hw)
  let J := (fun t : ℝ => t + (-τ)) ⁻¹' I.carrier
  refine ⟨J, fun t => z (t + (-τ)), I.isOpen.preimage (continuous_id.add continuous_const),
    show τ + (-τ) ∈ I.carrier by simpa only [add_neg_cancel] using hz.1, ?_, ?_⟩
  · simpa only [J, affineDomain, affineCurve_one, one_mul, preimage] using
      (Geo0701.C0105.affine_geodesic T (leviCivitaConnection h) I.carrier z 1 (-τ) hz.2.2.1)
  · intro t ht
    have he := heq (show t + (-τ) ∈ I.carrier ∩ Set.univ from ⟨ht, mem_univ _⟩)
    simpa only [neg_add_cancel_right] using he

end Lift

section Intrinsic

variable {n k : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}
  {E : BundleData.SmoothSubbundle (tangentBundle S) k}
  {A : Set (ModelChart n .euclidean M)} {p : M}

local instance : TopologicalSpace (leafSet A k p) := leafTopology A k p

private theorem leaf_differential_range
    {T : SmoothManifold k .euclidean (leafSet A k p)}
    (hT : IsIntegralLeaf (tangentDistribution E) A p T)
    (hi : IsSmoothMap T S Subtype.val) (x : leafSet A k p) :
    LinearMap.range (differential T S Subtype.val hi x) = E.fiber x.val := by
  obtain ⟨L, hL, hR⟩ := hT.2.2.2
  obtain ⟨D, _, hD⟩ := differential_exists T S Subtype.val hi x
  rw [hD _ (differential_spec T S Subtype.val hi x), ← hD _ (hL x)]
  exact hR x

private theorem leafPhase_preimage
    {T : SmoothManifold k .euclidean (leafSet A k p)}
    (hT : IsIntegralLeaf (tangentDistribution E) A p T)
    (hi : IsSmoothMap T S Subtype.val) (w : Phase S)
    (hp : w.1 ∈ leafSet A k p) (hw : w.2 ∈ E.fiber w.1) :
    ∃ z : Phase T, mapPhase Subtype.val hi z = w := by
  rcases w with ⟨x, v⟩
  let y : leafSet A k p := ⟨x, hp⟩
  have hv : v ∈ LinearMap.range (differential T S Subtype.val hi y) := by
    rwa [leaf_differential_range hT hi y]
  obtain ⟨z, hz⟩ := hv
  exact ⟨⟨y, z⟩, Sigma.ext rfl (heq_of_eq hz)⟩

private theorem leafPhase_injective
    {T : SmoothManifold k .euclidean (leafSet A k p)}
    (hT : IsIntegralLeaf (tangentDistribution E) A p T)
    (hi : IsSmoothMap T S Subtype.val) :
    Function.Injective (mapPhase Subtype.val hi) := by
  rintro ⟨x, v⟩ ⟨y, w⟩ h
  have hxy : x = y := Subtype.ext (congrArg Sigma.fst h)
  subst y
  have hd := SmoothManifolds.GlobalLeaves.differential_injective T S Subtype.val hi
    hT.2.1 x _ (differential_spec T S Subtype.val hi x)
  exact congrArg (Sigma.mk x) (hd (eq_of_heq ((Sigma.ext_iff.mp h).2)))

/-- A short interval of a tangent ambient geodesic lies in the plaque-chain
class through its center. Its initial velocity has an intrinsic preimage,
and the intrinsic solution projects to the ambient one on the interval. -/
private theorem geodesic_eventually_in_center_leaf
    (g : RiemannianMetric S)
    (hE : BundleData.IsParallelSubbundle (leviCivitaConnection g) E)
    (hA : IsCountableAdaptedAtlas (tangentDistribution E) A)
    (q : ℝ → Phase S) (hq : IsGeodesicOn S (leviCivitaConnection g) univ q)
    (τ : ℝ) (hv : (q τ).2 ∈ E.fiber (q τ).1) :
    ∀ᶠ t in 𝓝 τ, (q t).1 ∈ leafSet A k (q τ).1 := by
  let b := (q τ).1
  letI := leafTopology A k b
  obtain ⟨T, _, _, _, hT, _⟩ :=
    Geo06.MaximalIntegralLeaves.leaf_structures.{u,u} (tangentDistribution E) A hA b
  let f : leafSet A k b → M := Subtype.val
  have hf : IsSmoothMap T S f := hT.1
  let i : SmoothImmersion T S f :=
    ⟨hf, differential T S f hf, differential_spec T S f hf,
      fun x => SmoothManifolds.GlobalLeaves.differential_injective T S f hf hT.2.1 x _
        (differential_spec T S f hf x)⟩
  let h := P202.Geometry.SmoothMetrics.pullbackMetric g f i
  have hm : IsMetricPreserving h g f (differential T S f hf) := fun _ _ _ => rfl
  obtain ⟨w, hw⟩ := leafPhase_preimage hT hf (q τ) (Relation.EqvGen.refl b) hv
  obtain ⟨J, r, hJ, hτ, _, hr⟩ :=
    local_geodesic_lift g h E hE f hf (leaf_differential_range hT hf) hm q hq τ w hw
  filter_upwards [hJ.mem_nhds hτ] with t ht
  have he := congrArg Sigma.fst (hr t ht)
  change (r t).1.val = (q t).1 at he
  exact he ▸ (r t).1.property

end Intrinsic

theorem globalLeafGeodesic : GlobalLeafGeodesic.{u} := by
  intro n k M _ _ S g E hE hc A hA p
  letI := leafTopology A k p
  intro T h _ hT hi hm w
  let L : Phase T → Phase S := mapPhase Subtype.val hi
  have hRan := leaf_differential_range hT hi
  let F := riemannianGeodesicFamily g
  let q := F.curve (L w)
  have hmax := riemannianGeodesicFamily_spec g (L w)
  have hq0 : q 0 = L w := hmax.2.1
  have hq : IsGeodesicOn S (leviCivitaConnection g) univ q := by
    have hd := hmax.2.2.1
    rw [complete_geodesicDomain g hc (L w)] at hd
    exact hd
  have hw : (L w).2 ∈ E.fiber (L w).1 := by
    change differential T S Subtype.val hi w.1 w.2 ∈ E.fiber w.1.val
    rw [← hRan]
    exact LinearMap.mem_range_self _ _
  have htan : ∀ t, (q t).2 ∈ E.fiber (q t).1 := ambientGeodesic_tangent g E hE hc (L w) hw
  let Q : Set ℝ := {t | (q t).1 ∈ leafSet A k p}
  have hlocal (τ : ℝ) : ∀ᶠ t in 𝓝 τ, t ∈ Q ↔ τ ∈ Q := by
    filter_upwards [geodesic_eventually_in_center_leaf g hE hA q hq τ (htan τ)] with t ht
    exact ⟨fun hx => Relation.EqvGen.trans _ _ _ hx (Relation.EqvGen.symm _ _ ht),
      fun hx => Relation.EqvGen.trans _ _ _ hx ht⟩
  have hclopen : IsClopen Q := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun τ hτ =>
        (hlocal τ).mono fun _ he ht => hτ (he.mp ht)
    · exact isOpen_iff_mem_nhds.mpr fun τ hτ => (hlocal τ).mono fun _ he => he.mpr hτ
  have hzero : 0 ∈ Q := by
    change (q 0).1 ∈ leafSet A k p
    rw [hq0]
    exact w.1.property
  have hmem (t : ℝ) : (q t).1 ∈ leafSet A k p := by
    change t ∈ Q
    rw [hclopen.eq_univ ⟨0, hzero⟩]
    trivial
  have hlift (t : ℝ) : ∃ z : Phase T, L z = q t :=
    leafPhase_preimage hT hi (q t) (hmem t) (htan t)
  choose r hr using hlift
  have hinj : Function.Injective L := leafPhase_injective hT hi
  refine ⟨r, hinj ((hr 0).trans hq0), ?_, hr⟩
  intro τ _
  obtain ⟨J, z, hJ, hτ, hz, hproj⟩ :=
    local_geodesic_lift g h E hE Subtype.val hi hRan hm q hq τ (r τ) (hr τ)
  have heq : z =ᶠ[𝓝 τ] r := by
    filter_upwards [hJ.mem_nhds hτ] with t ht
    exact hinj ((hproj t ht).trans (hr t).symm)
  exact P202.Geometry.GaussLemma.geodesicAt_congr (leviCivitaConnection h) heq (hz τ hτ)

theorem intrinsicLeaf_complete : IntrinsicLeafComplete.{u} := by
  intro n k M _ _ S g E hE hc A hA p
  letI := leafTopology A k p
  intro T h hconn hcharts hT hi hm
  letI : ConnectedSpace (leafSet A k p) := hconn
  apply (complete_iff_geodesicallyComplete h).mpr
  intro w I q hq
  obtain ⟨r, hr0, hr, _⟩ := globalLeafGeodesic g E hE hc A hA p T h hcharts hT hi hm w
  exact Subset.antisymm (subset_univ _)
    (hq.2.2.2 D13Unified.OpenTimeInterval.whole r (mem_univ _) hr0 hr).1

end Geo0702.Holonomy.LeafCompleteness
