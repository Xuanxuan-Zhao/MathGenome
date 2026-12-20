import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LoopSets
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ParallelCriterion
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Transport
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.InvariantSubbundles
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ConstantRankBundleMorphisms
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothBundleSections
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Geo0702.Holonomy.InvariantSubbundles

open Set Filter
open scoped Topology ContDiff
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.BundleData
open SmoothManifolds.BundleMetricData SmoothManifolds.PathIntegration
open Specs.Geo0702.Holonomy.InvariantSubbundles

universe u v w

variable {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

open SmoothManifolds (ModelKind)
open Specs.Geo0702.Core.Transport (SmoothFamilyPiece)
open private singleSubdivision from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Base

/-- The paths from a chart centre to the points of a sufficiently small ball
form a smooth family on the whole closed parameter interval. -/
private theorem exists_radialPaths (p : M) (O : Set M) (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ (e : ModelChart n .euclidean M) (_ : e ∈ S.smoothStructure.val) (_ : p ∈ e.source)
      (W : Set (Euclidean n)) (_ : IsOpen W) (_ : (e p).val ∈ W)
      (γ : Euclidean n → PiecewiseSmoothPath S 0 1),
      (∀ z ∈ W, (γ z).start = p ∧
        (γ z).finish = e.symm ((Homeomorph.Set.univ (Euclidean n)).symm z) ∧
        (γ z).finish ∈ O ∩ e.source) ∧
      ContinuousOn (fun q : Euclidean n × Icc (0 : ℝ) 1 => γ q.1 q.2) (W ×ˢ univ) ∧
      SmoothFamilyPiece γ W 0 1 := by
  classical
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  let L : Euclidean n ≃ₜ ModelSpace n .euclidean := (Homeomorph.Set.univ _).symm
  let f : Euclidean n → M := e.symm ∘ L
  have heL : L (e p).val = e p := Subtype.ext rfl
  have hLp : L (e p).val ∈ e.target := heL.symm ▸ e.map_source hp
  have hfp : f (e p).val = p := by
    change e.symm (L (e p).val) = p
    rw [heL, e.left_inv hp]
  have hf : ∀ z, L z ∈ e.target → ContinuousAt f z :=
    fun z hz => (e.symm.continuousAt hz).comp L.continuous.continuousAt
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (L.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hLp))
      ((hf _ hLp).preimage_mem_nhds (hO.mem_nhds (hfp.symm ▸ hpO))))
  let W := Metric.ball (e p).val ε
  have hpW : (e p).val ∈ W := Metric.mem_ball_self hε
  have htarget {z} (hz : z ∈ W) : L z ∈ e.target := (hεsub hz).1
  have hsource {z} (hz : z ∈ W) : f z ∈ e.source := e.map_target (htarget hz)
  let line : Euclidean n × ℝ → Euclidean n :=
    fun q => (1 - q.2) • (e p).val + q.2 • q.1
  have hline : ContDiff ℝ ∞ line := by
    exact ((contDiff_const.sub contDiff_snd).smul contDiff_const).add
      (contDiff_snd.smul contDiff_fst)
  have hw {z t} (hz : z ∈ W) (ht : t ∈ Icc (0 : ℝ) 1) : line (z,t) ∈ W :=
    (convex_ball _ _) hpW hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hcoord {z} (hz : z ∈ W) : (e (f z)).val = z := by
    change (e (e.symm (L z))).val = z
    rw [e.right_inv (htarget hz)]
    rfl
  let path (z : Euclidean n) (hz : z ∈ W) : PiecewiseSmoothPath S 0 1 := by
    let c : ℝ → M := fun t => f (line (z,t))
    have hl : ContDiff ℝ ∞ (fun t => line (z,t)) :=
      hline.comp (contDiff_const.prodMk contDiff_id)
    have hcs : SmoothOnInterval S c 0 1 :=
      SmoothManifolds.PeriodCriterion.smoothOnInterval_of_chart_coordinates S e he c 0 1
        zero_le_one (fun t ht => ((hf _ (htarget (hw hz ht))).comp (f := fun t : ℝ => line (z,t))
          (show ContinuousAt (fun t : ℝ => line (z,t)) t from
            hl.continuous.continuousAt)).continuousWithinAt)
        (fun t ht => hsource (hw hz ht)) _ hl (fun _ ht => hcoord (hw hz ht))
    have hcp : PiecewiseSmoothOn S c 0 1 := by
      apply piecewiseSmoothOn_of_smoothPieces S c (singleSubdivision zero_lt_one)
      intro i hi
      have : i = 0 := by change i < 1 at hi; omega
      subst i
      simpa [singleSubdivision] using hcs
    exact ⟨zero_le_one, fun t => c t,
      piecewiseSmoothOn_congr hcp (fun t ht => IccExtend_of_mem zero_le_one _ ht)⟩
  let γ : Euclidean n → PiecewiseSmoothPath S 0 1 := fun z =>
    if hz : z ∈ W then path z hz else (BasedPath.constant S p zero_le_one).val
  have hγ {z} (hz : z ∈ W) (t : Icc (0 : ℝ) 1) : γ z t = f (line (z,t)) := by
    simp only [γ, dite_eq_left hz]
    rfl
  refine ⟨e, he, hp, W, Metric.isOpen_ball, hpW, γ, ?_, ?_, ?_⟩
  · intro z hz
    have hzero : line (z,0) = (e p).val := by simp [line]
    have hone : line (z,1) = z := by simp [line]
    change γ z ⟨0, _⟩ = p ∧ γ z ⟨1, _⟩ = f z ∧ γ z ⟨1, _⟩ ∈ O ∩ e.source
    rw [hγ hz, hγ hz, hzero, hone, hfp]
    exact ⟨rfl, rfl, (hεsub hz).2, hsource hz⟩
  · apply ContinuousOn.congr _ (fun q hq => hγ hq.1 q.2)
    intro q hq
    have hlq : ContinuousAt (fun s : Euclidean n × Icc (0 : ℝ) 1 =>
        line (s.1,s.2)) q :=
      (hline.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).continuousAt
    exact ((hf _ (htarget (hw hq.1 q.2.property))).comp
      (f := fun s : Euclidean n × Icc (0 : ℝ) 1 => line (s.1,s.2)) hlq).continuousWithinAt
  · intro z hz t ht d hd hdt
    let D := W ×ˢ Icc (0 : ℝ) 1
    have heq {q : Euclidean n × ℝ} (hq : q ∈ D) :
        IccExtend (γ q.1).ordered (γ q.1).toFun q.2 = f (line q) :=
      (IccExtend_of_mem _ _ hq.2).trans (hγ hq.1 ⟨q.2, hq.2⟩)
    have hzt : (z,t) ∈ D := ⟨hz, ht⟩
    have hdt' : f (line (z,t)) ∈ d.source := heq hzt ▸ hdt
    obtain ⟨U, hU, hUpt, G, hG, heG⟩ := SmoothManifolds.chartContDiffAt_of_compatible
      (S.smoothStructure.property.1.2 e he d hd) (hsource (hw hz ht)) hdt'
    refine ⟨line ⁻¹' U, hU.preimage hline.continuous, ?_, G ∘ line,
      hG.comp hline.contDiffOn (fun _ hy => hy), ?_⟩
    · change line (z,t) ∈ U
      rw [← hcoord (hw hz ht)]
      exact hUpt
    · have hc : ContinuousAt (f ∘ line) (z,t) :=
        (hf _ (htarget (hw hz ht))).comp hline.continuous.continuousAt
      have hev := (heG.symm.comp_tendsto hc).filter_mono (nhdsWithin_le_nhds (s := D))
      filter_upwards [hev, (self_mem_nhdsWithin : D ∈ 𝓝[D] (z,t))] with q hq hqD
      change (d (f (line q))).val = G (e (f (line q))).val at hq
      change G (line q) = (d (IccExtend (γ q.1).ordered (γ q.1).toFun q.2)).val
      rw [heq hqD, hq, hcoord (hw hqD.1 hqD.2)]

private theorem exists_local_basedPaths (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, Nonempty (BasedPath S 0 1 p q) := by
  obtain ⟨e, he, hp, W, hW, hpW, γ, hend, _, _⟩ :=
    exists_radialPaths (S := S) p univ isOpen_univ (mem_univ p)
  let U := e.source ∩ (fun q => (e q).val) ⁻¹' W
  have hU : IsOpen U := (continuous_subtype_val.comp_continuousOn e.continuousOn).isOpen_inter_preimage e.open_source hW
  refine ⟨U, hU, ⟨hp,hpW⟩, ?_⟩
  intro q hq
  obtain ⟨hs, ht, _⟩ := hend (e q).val hq.2
  have hh : (Homeomorph.Set.univ (Euclidean n)).symm (e q).val = e q := Subtype.ext rfl
  exact ⟨⟨γ (e q).val, hs, ht.trans (hh ▸ e.left_inv hq.1)⟩⟩

/-- Any two points of a connected smooth manifold can be joined by a
piecewise smooth path on the unit interval. -/
theorem exists_basedPath [ConnectedSpace M] (p q : M) : Nonempty (BasedPath S 0 1 p q) := by
  let A : Set M := {x | Nonempty (BasedPath S 0 1 p x)}
  have hpA : p ∈ A := ⟨BasedPath.constant S p zero_le_one⟩
  have hlocal (x : M) : ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, (y ∈ A ↔ x ∈ A) := by
    obtain ⟨U, hU, hx, h⟩ := exists_local_basedPaths (S := S) x
    refine ⟨U, hU, hx, ?_⟩
    intro y hy
    obtain ⟨γ⟩ := h y hy
    exact ⟨fun ⟨η⟩ => ⟨η.concat γ.reverse⟩, fun ⟨η⟩ => ⟨η.concat γ⟩⟩
  have hA : IsClopen A := by
    constructor
    · apply isOpen_compl_iff.mp
      rw [isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨U, hU, hxU, h⟩ := hlocal x
      exact mem_of_superset (hU.mem_nhds hxU) (fun y hy hyA => hx ((h y hy).mp hyA))
    · rw [isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨U, hU, hxU, h⟩ := hlocal x
      exact mem_of_superset (hU.mem_nhds hxU) (fun y hy => (h y hy).mpr hx)
  have hAu := hA.eq_univ ⟨p,hpA⟩
  exact show q ∈ A by rw [hAu]; exact mem_univ q

private noncomputable def pathEquiv (C : BundleConnection B) {a b : ℝ} {p q : M}
    (γ : BasedPath S a b p q) : E p ≃ₗ[ℝ] E q := by
  let L := (parallelTransportAt_linearEquiv C γ.val
    ⟨a, left_mem_Icc.mpr γ.val.ordered⟩ ⟨b, right_mem_Icc.mpr γ.val.ordered⟩).choose
  let L' : E γ.val.start ≃ₗ[ℝ] E γ.val.finish := L
  exact cast (congrArg (fun z => E p ≃ₗ[ℝ] E z) γ.property.2)
    (cast (congrArg (fun z => E z ≃ₗ[ℝ] E γ.val.finish) γ.property.1) L')

private theorem pathEquiv_apply (C : BundleConnection B) {a b : ℝ} {p q : M}
    (γ : BasedPath S a b p q) (x : E p) :
    pathEquiv C γ x = γ.parallelTransport C x := by
  rcases γ with ⟨γ, h₁, h₂⟩
  subst p q
  exact (parallelTransportAt_linearEquiv C γ
    ⟨a, left_mem_Icc.mpr γ.ordered⟩ ⟨b, right_mem_Icc.mpr γ.ordered⟩).choose_spec.1 x

private theorem basedTransport_pairing (C : BundleConnection B) (g : EuclideanMetric B)
    (hC : IsMetricCompatible C g.form) {a b : ℝ} {p q : M} (γ : BasedPath S a b p q)
    (x y : E p) :
    g.form q (γ.parallelTransport C x) (γ.parallelTransport C y) = g.form p x y := by
  rcases γ with ⟨γ, h₁, h₂⟩
  subst p q
  exact parallelTransportAt_pairing C g.form g.smooth hC γ _ _ x y

private theorem pathEquiv_map_eq [ConnectedSpace M]
    (C : BundleConnection B) (g : EuclideanMetric B) (hC : IsMetricCompatible C g.form)
    {p q : M} (V : Submodule ℝ (E p))
    (hV : ∀ A : fiberOrthogonalGroup (g.form p), A ∈ fullHolonomy C g hC p →
      (A : E p ≃ₗ[ℝ] E p) '' (V : Set (E p)) = (V : Set (E p)))
    {a b c d : ℝ} (γ : BasedPath S a b p q) (η : BasedPath S c d p q) :
    (V.map (pathEquiv C γ).toLinearMap) = V.map (pathEquiv C η).toLinearMap := by
  let β := γ.concat η.reverse
  let A : fiberOrthogonalGroup (g.form p) := ⟨pathEquiv C β, by
    change ∀ x y, g.form p (pathEquiv C β x) (pathEquiv C β y) = g.form p x y
    intro x y
    simpa only [pathEquiv_apply] using basedTransport_pairing C g hC β x y⟩
  have hA : A ∈ fullHolonomy C g hC p := ⟨0, 1, β, pathEquiv_apply C β⟩
  have he (x : E p) : η.parallelTransport C ((A : E p ≃ₗ[ℝ] E p) x) =
      γ.parallelTransport C x := by
    change η.parallelTransport C (pathEquiv C β x) = _
    rw [pathEquiv_apply, BasedPath.parallelTransport_concat]
    exact (BasedPath.parallelTransport_reverse C η).2 _
  apply SetLike.coe_injective
  change pathEquiv C γ '' (V : Set (E p)) = pathEquiv C η '' (V : Set (E p))
  calc
    pathEquiv C γ '' (V : Set (E p)) =
        pathEquiv C η '' ((A : E p ≃ₗ[ℝ] E p) '' (V : Set (E p))) := by
      rw [Set.image_image]
      exact Set.image_congr' (fun x => by
        simpa only [Function.comp_apply, pathEquiv_apply C γ, pathEquiv_apply C η]
          using (he x).symm)
    _ = _ := congrArg (fun T => pathEquiv C η '' T) (hV A hA)

private theorem orthogonal_image
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {gX : LinearMap.BilinForm ℝ X} {gY : LinearMap.BilinForm ℝ Y}
    (L : X ≃ₗ[ℝ] Y) (hL : ∀ x y, gY (L x) (L y) = gX x y)
    (V : Submodule ℝ X) :
    (gX.orthogonal V).map L.toLinearMap = gY.orthogonal (V.map L.toLinearMap) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    intro z hz
    rcases hz with ⟨a, ha, rfl⟩
    exact (hL a x).trans (hx a ha)
  · intro hy
    refine ⟨L.symm y, ?_, L.apply_symm_apply y⟩
    intro x hx
    rw [← hL, L.apply_symm_apply]
    exact hy (L x) ⟨x, hx, rfl⟩

private theorem basedTransport_image_of_parallel
    (C : BundleConnection B) (g : EuclideanMetric B) (hC : IsMetricCompatible C g.form)
    {d : ℕ} (D : SmoothSubbundle B d) (hD : IsParallelSubbundle C D)
    {a b : ℝ} {p q : M} (γ : BasedPath S a b p q) :
    γ.parallelTransport C '' (D.fiber p : Set (E p)) = (D.fiber q : Set (E q)) := by
  rcases γ with ⟨γ, h₁, h₂⟩
  subst p q
  exact (ParallelCriterion.parallelSubbundle_iff_endpoint_transport C g hC D).mp hD γ

private theorem parallel_of_basedTransport_image
    (C : BundleConnection B) (g : EuclideanMetric B) (hC : IsMetricCompatible C g.form)
    {d : ℕ} (D : SmoothSubbundle B d)
    (hD : ∀ {a b : ℝ} {p q : M} (γ : BasedPath S a b p q),
      γ.parallelTransport C '' (D.fiber p : Set (E p)) = (D.fiber q : Set (E q))) :
    IsParallelSubbundle C D := by
  apply (ParallelCriterion.parallelSubbundle_iff_endpoint_transport C g hC D).mpr
  intro a b γ
  exact hD (⟨γ,rfl,rfl⟩ : BasedPath S a b γ.start γ.finish)

private theorem exists_transportedFibers [ConnectedSpace M]
    (C : BundleConnection B) (g : EuclideanMetric B) (hC : IsMetricCompatible C g.form)
    (p : M) (V : Submodule ℝ (E p))
    (hV : ∀ A : fiberOrthogonalGroup (g.form p), A ∈ fullHolonomy C g hC p →
      (A : E p ≃ₗ[ℝ] E p) '' (V : Set (E p)) = (V : Set (E p))) :
    ∃ K : (q : M) → Submodule ℝ (E q),
      K p = V ∧
      (∀ {a b : ℝ} {q : M} (γ : BasedPath S a b p q),
        γ.parallelTransport C '' (V : Set (E p)) = (K q : Set (E q))) ∧
      ∀ {a b : ℝ} {x y : M} (γ : BasedPath S a b x y),
        (K x).map (pathEquiv C γ).toLinearMap = K y := by
  let γ₀ (q : M) := Classical.choice (exists_basedPath (S := S) p q)
  let K (q : M) := V.map (pathEquiv C (γ₀ q)).toLinearMap
  have hK {a b : ℝ} {q : M} (γ : BasedPath S a b p q) :
      γ.parallelTransport C '' (V : Set (E p)) = (K q : Set (E q)) := by
    have h := congrArg (fun L : Submodule ℝ (E q) => (L : Set (E q)))
      (pathEquiv_map_eq C g hC V hV γ (γ₀ q))
    exact (Set.image_congr' (fun x => (pathEquiv_apply C γ x).symm)).trans h
  refine ⟨K, ?_, @hK, ?_⟩
  · apply SetLike.coe_injective
    have hh := hK (BasedPath.constant S p (show (0 : ℝ) ≤ 1 from zero_le_one))
    rw [← hh]
    exact (Set.image_congr' (BasedPath.parallelTransport_constant C
      (BasedPath.constant S p (show (0 : ℝ) ≤ 1 from zero_le_one)) (fun _ => rfl))).trans
      (Set.image_id' _)
  · intro a b x y γ
    apply SetLike.coe_injective
    change pathEquiv C γ '' (K x : Set (E x)) = (K y : Set (E y))
    rw [← hK (γ₀ x), Set.image_image, ← hK ((γ₀ x).concat γ)]
    exact Set.image_congr' (fun u => by
      rw [pathEquiv_apply, BasedPath.parallelTransport_concat])

open SmoothManifolds.MapData SmoothManifolds.FrameData
open private sectionCoordinates smoothAt_of_sectionCoordinates transitionExtension pullbackExtension
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothBundleSections

private theorem coordinates_basedTransport (C : BundleConnection B) {p q : M}
    (γ : BasedPath S 0 1 p q) (i k : ι) (hi : p ∈ B.baseSet i) (x : E p) :
    ((B.trivialization k) ⟨q, γ.parallelTransport C x⟩).2 =
      ((B.trivialization k) ⟨γ.val.finish, parallelTransport C γ.val
        ((B.trivialization i).symm γ.val.start (B.fiberCoordinates i p hi x))⟩).2 := by
  rcases γ with ⟨γ, h₁, h₂⟩
  subst p q
  rw [← SmoothVectorBundle.fiberCoordinates_symm_apply B i γ.start hi,
    LinearEquiv.symm_apply_apply]
  rfl

/-- Smooth dependence of the transport ODE gives smooth local sections by
transporting any one initial vector along terminal coordinate rays. -/
private theorem exists_smooth_radialTransport (C : BundleConnection B) (p : M) :
    ∃ (U : Set M) (hU : IsOpen U), p ∈ U ∧
      ∃ γ : (q : U) → BasedPath S 0 1 p q.val,
        ∀ x : E p, ManifoldSmooth (openSubsetAtlas S.smoothStructure.val U hU)
          B.totalManifold.smoothStructure.val
          (fun q : U => (⟨q.val, (γ q).parallelTransport C x⟩ :
            Bundle.TotalSpace (Euclidean r) E)) := by
  obtain ⟨i, hi⟩ := B.covers p
  have hiopen : IsOpen (B.baseSet i) :=
    B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet
  obtain ⟨e, he, hp, W, hW, hpW, paths, hend, hcont, hfamily⟩ :=
    exists_radialPaths (S := S) p (B.baseSet i) hiopen hi
  let U := e.source ∩ (fun q => (e q).val) ⁻¹' W
  have hU : IsOpen U :=
    (continuous_subtype_val.comp_continuousOn e.continuousOn).isOpen_inter_preimage
      e.open_source hW
  let χ : U → Euclidean n := fun q => (e q.val).val
  have hχ (q : U) : χ q ∈ W := q.property.2
  let γ (q : U) : BasedPath S 0 1 p q.val := by
    obtain ⟨hs, ht, _⟩ := hend (χ q) (hχ q)
    have hL : (Homeomorph.Set.univ (Euclidean n)).symm (χ q) = e q.val := Subtype.ext rfl
    exact ⟨paths (χ q), hs, ht.trans (by rw [hL, e.left_inv q.property.1])⟩
  have hbase (q : U) : q.val ∈ B.baseSet i :=
    (γ q).property.2 ▸ (hend (χ q) (hχ q)).2.2.1
  have hχsmooth (q : U) : VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U hU) χ q := by
    refine ⟨(continuous_subtype_val.continuousAt.comp (e.continuousAt q.property.1)).comp
      continuousAt_subtype_val, ?_⟩
    rintro _ ⟨hne, d, hd, rfl⟩ hqd
    have hqd' : q.val ∈ d.source := by simpa using hqd
    exact pullbackExtension
      (transitionExtension (S.smoothStructure.property.1.2 d hd e he) hqd' q.property.1)
      continuousAt_subtype_val
  refine ⟨U, hU, ⟨hp,hpW⟩, γ, ?_⟩
  intro x q
  let σ (y : U) := (γ y).parallelTransport C x
  apply smoothAt_of_sectionCoordinates (B := B) (s := σ) _ _ i q (hbase q)
  let v := B.fiberCoordinates i p hi x
  let s : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let t : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let node : Fin 2 → ℝ := fun j => j.val
  have hm : Monotone node := fun _ _ h => Nat.cast_le.mpr h
  have hs : (paths (χ q)) s ∈ B.baseSet i := by
    change (paths (χ q)).start ∈ B.baseSet i
    rw [(hend (χ q) (hχ q)).1]
    exact hi
  have ht : (paths (χ q)) t ∈ B.baseSet i :=
    (hend (χ q) (hχ q)).2.2.1
  obtain ⟨O, hO, hqO, F, hF, heq⟩ := parallelTransportAt_smooth C paths W hW hcont
    (m := 0) node hm (by norm_num [node]) (by norm_num [node, Fin.val_last]) (fun j => by
      have hj : j = 0 := Fin.eq_zero j
      subst j
      simpa [node] using hfamily) s 0 i i (χ q) (hχ q) t (by norm_num [node,t]) hs ht v
  let J : Euclidean n → (Euclidean n × ℝ) × Euclidean r := fun z => ((z,1),v)
  have hJ : ContDiff ℝ ∞ J :=
    (contDiff_id.prodMk contDiff_const).prodMk contDiff_const
  have hlim : Tendsto (J ∘ χ) (𝓝 q) (𝓝[(W ×ˢ Icc (0 : ℝ) 1) ×ˢ univ] (J (χ q))) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hJ.continuous.continuousAt.comp (hχsmooth q).1,
        Eventually.of_forall (fun y => ⟨⟨hχ y,t.property⟩, mem_univ _⟩)⟩
  have hO' : IsOpen (J ⁻¹' O) := hO.preimage hJ.continuous
  have hF' : ContDiffOn ℝ ∞ (F ∘ J) (J ⁻¹' O) :=
    hF.comp hJ.contDiffOn (fun _ hy => hy)
  apply VectorSmoothAt.congr (SmoothManifolds.FrameData.VectorSmoothAt.postcompOn (hχsmooth q) hO' hqO hF')
  have hn0 : node (Fin.castSucc (0 : Fin 1)) = 0 := by norm_num [node]
  have hn1 : node (Fin.succ (0 : Fin 1)) = 1 := by norm_num [node]
  rw [hn0, hn1] at heq
  filter_upwards [heq.comp_tendsto hlim] with y hy
  refine hy.trans ?_
  have hty : projIcc 0 1 (paths (χ y)).ordered 1 = t :=
    projIcc_of_mem _ t.property
  change ((B.trivialization i) ⟨paths (χ y) (projIcc 0 1 (paths (χ y)).ordered 1),
      parallelTransportAt C (paths (χ y)) s (projIcc 0 1 (paths (χ y)).ordered 1)
        ((B.trivialization i).symm (paths (χ y) s) v)⟩).2 = _
  rw [hty]
  exact (coordinates_basedTransport C (γ y) i i hi x).symm

private theorem smooth_of_transport_invariant [ConnectedSpace M]
    (C : BundleConnection B) (p : M) (K : (q : M) → Submodule ℝ (E q))
    (hK : ∀ {a b : ℝ} {x y : M} (γ : BasedPath S a b x y),
      (K x).map (pathEquiv C γ).toLinearMap = K y) :
    IsSmoothSubbundle B (Module.finrank ℝ (K p)) K := by
  let (q : M) : Module.Finite ℝ (E q) := SmoothManifolds.ConstantRankBundles.finite_fiber B q
  apply (Geo06.ConstantRankBundleMorphisms.isSmoothSubbundle_iff_localBasis B _ K).mpr
  intro q
  obtain ⟨U,hU,hq,γ,hγ⟩ := exists_smooth_radialTransport C q
  let d := Module.finrank ℝ (K p)
  have hd : Module.finrank ℝ (K q) = d := by
    let δ := Classical.choice (exists_basedPath (S := S) p q)
    let A := ((pathEquiv C δ).submoduleMap (K p)).trans
      (LinearEquiv.ofEq _ _ (hK δ))
    exact A.finrank_eq.symm
  let b := Module.finBasisOfFinrankEq ℝ (K q) hd
  let L (y : U) : K q ≃ₗ[ℝ] K y.val :=
    ((pathEquiv C (γ y)).submoduleMap (K q)).trans (LinearEquiv.ofEq _ _ (hK (γ y)))
  refine ⟨U,hU,hq,⟨⟨fun y => b.map (L y), fun j => ?_⟩⟩⟩
  convert hγ (b j).val using 1
  funext y
  congr 1
  exact pathEquiv_apply C (γ y) (b j).val

/-- Full-holonomy invariant subspaces extend uniquely by parallel transport. -/
theorem invariantSubbundle_extension : InvariantSubbundleExtension.{u,v,w} := by
  intro n r M _ _ S ι E _ _ _ B C g hC p V hV
  obtain ⟨K, hp, hpaths, hmap⟩ := exists_transportedFibers C g hC p V hV
  let F₀ (q : M) := (g.form q).orthogonal (K q)
  have hF {a b : ℝ} {x y : M} (γ : BasedPath S a b x y) :
      (F₀ x).map (pathEquiv C γ).toLinearMap = F₀ y := by
    change ((g.form x).orthogonal (K x)).map (pathEquiv C γ).toLinearMap =
      (g.form y).orthogonal (K y)
    exact (orthogonal_image (pathEquiv C γ)
      (by simpa only [pathEquiv_apply] using basedTransport_pairing C g hC γ) (K x)).trans
        (congrArg (g.form y).orthogonal (hmap γ))
  let D : SmoothSubbundle B (Module.finrank ℝ (K p)) :=
    ⟨K, smooth_of_transport_invariant C p K (@hmap)⟩
  let F : SmoothSubbundle B (Module.finrank ℝ (F₀ p)) :=
    ⟨F₀, smooth_of_transport_invariant C p F₀ (@hF)⟩
  have hparallel {f : (q : M) → Submodule ℝ (E q)} {d : ℕ} (hs : IsSmoothSubbundle B d f)
      (hi : ∀ {a b : ℝ} {x y : M} (γ : BasedPath S a b x y),
        (f x).map (pathEquiv C γ).toLinearMap = f y) :
      IsParallelSubbundle C (⟨f, hs⟩ : SmoothSubbundle B d) := by
    apply parallel_of_basedTransport_image C g hC
    intro a b x y γ
    exact (Set.image_congr' (fun z => (pathEquiv_apply C γ z).symm)).trans
      (congrArg (fun L : Submodule ℝ (E y) => (L : Set (E y))) (hi γ))
  refine ⟨_, D, _, F, hparallel D.smooth (@hmap), hp, @hpaths, ?_,
    hparallel F.smooth (@hF), fun _ => rfl, congrArg (g.form p).orthogonal hp⟩
  intro d' D' hD' hp'
  funext q
  obtain ⟨γ⟩ := exists_basedPath (S := S) p q
  have h := basedTransport_image_of_parallel C g hC D' hD' γ
  rw [hp'] at h
  exact SetLike.coe_injective (h.symm.trans (hpaths γ))

end Geo0702.Holonomy.InvariantSubbundles
