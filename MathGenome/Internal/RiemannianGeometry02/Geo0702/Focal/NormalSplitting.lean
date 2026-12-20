import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.NormalSplitting
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.ImmersionGeometry
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Metric
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GeodesicIVP
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ParallelTransport
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace Geo0702.Focal.NormalSplitting

open SmoothManifolds (differential)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.BundleData SmoothManifolds.MapData
open P202.MetricData P202.CurveConnectionData P202.ConnectionData
open Specs.Geo0702.Focal.FocalData Specs.Geo0702.Focal.NormalSplitting
open Set Filter
open scoped Topology
open P202.Geometry

open private map_tangent_sub from MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.ImmersionGeometry

universe u
variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
  (D : EmbeddedSubmanifold S T f g h)

local instance : TopologicalSpace (NormalVector D) := (normalBundle D).topology

private abbrev bundle := (normalBundle D).bundle

theorem bundle_charts : BundleChartsType.{u} := by
  intro n m M N _ _ S T f g h D z
  obtain ⟨i, hi⟩ := (bundle D).covers z.proj
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 z.proj
  exact ⟨i, e, he, hi, hp, (bundle D).chart_mem i e he,
    (mem_bundleChart_source _ _ _ _).mpr ⟨(bundle D).trivialization_baseSet i ▸ hi, hp⟩⟩

/-- A straight line in a chart realizes the prescribed tangent vector. -/
private theorem realizeInChart (z : NormalVector D) (v : NormalTangent D z)
    (e : ModelChart (n + (m - n)) .euclidean (NormalVector D))
    (he : e ∈ (normalManifold D).smoothStructure.val) (hp : z ∈ e.source) :
    ∃ c : ℝ → NormalVector D, ∃ hz : c 0 = z,
      ContinuousAt c 0 ∧ ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (e (c s)).val) 0 ∧
      HasVelocityWithinAt (normalManifold D) c univ 0 (hz.symm ▸ v) := by
  let E := (tangentStructure (normalManifold D)).fiberCoordinates.equiv e he z hp
  let w := E v
  let c := GeodesicIVP.chartLine e z w
  have hz : c 0 = z := GeodesicIVP.chartLine_zero e z hp w
  have hc := GeodesicIVP.chartLine_continuousAt e z hp w
  have hp' : c 0 ∈ e.source := hz.symm ▸ hp
  refine ⟨c, hz, hc, ?_, ⟨hc.continuousWithinAt, e, he, hp', ?_⟩⟩
  · apply ContDiffAt.congr_of_eventuallyEq _ (GeodesicIVP.chartLine_chart_germ e z hp w)
    exact contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  · have hw : (tangentStructure (normalManifold D)).fiberCoordinates.equiv e he (c 0) hp' (hz.symm ▸ v) = w := by
      have aux (q : NormalVector D) (hq : q = z) (h : q ∈ e.source) :
          (tangentStructure (normalManifold D)).fiberCoordinates.equiv e he q h (hq.symm ▸ v) = w := by
        subst q
        rfl
      exact aux (c 0) hz hp'
    rw [hw]
    exact (GeodesicIVP.chartLine_deriv e z hp w).hasDerivWithinAt

private theorem realize (z : NormalVector D) (v : NormalTangent D z) :
    ∃ c : ℝ → NormalVector D, ∃ hz : c 0 = z,
      SmoothGerm D c 0 ∧ HasVelocityWithinAt (normalManifold D) c univ 0 (hz.symm ▸ v) := by
  obtain ⟨e, he, hp⟩ := (normalManifold D).smoothStructure.property.1.1 z
  obtain ⟨c, hz, hc, hs, hv⟩ := realizeInChart D z v e he hp
  exact ⟨c, hz, ⟨hc, e, he, hz.symm ▸ hp, hs⟩, hv⟩

theorem curve_realization : CurveRealizationType.{u} := by
  intro n m M N _ _ S T f g h D L z xw
  exact realize D z ((L z).symm xw)

section BundleCoordinates

open Bundle

variable {r : ℕ} {ι : Type u} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]

private structure BundleCoordinates (B : SmoothVectorBundle S r ι E)
    (z : TotalSpace (Euclidean r) E) where
  index : ι
  base : ModelChart n .euclidean M
  baseSmooth : base ∈ S.smoothStructure.val
  inTrivialization : z.proj ∈ B.baseSet index
  inBase : z.proj ∈ base.source

variable {B : SmoothVectorBundle S r ι E} {z : TotalSpace (Euclidean r) E}
variable (C : Connection B)

private abbrev totalChart (a : BundleCoordinates B z) :=
  bundleChart B.coordinates (B.trivialization a.index) a.base

private theorem totalChart_mem (a : BundleCoordinates B z) :
    totalChart a ∈ B.totalManifold.smoothStructure.val :=
  B.chart_mem a.index a.base a.baseSmooth

private theorem totalChart_source (a : BundleCoordinates B z) : z ∈ (totalChart a).source :=
  (mem_bundleChart_source _ _ _ _).mpr
    ⟨B.trivialization_baseSet a.index ▸ a.inTrivialization, a.inBase⟩

private abbrev frame (a : BundleCoordinates B z) :=
  SmoothManifolds.ConstantRankBundles.trivializationFrame B a.index

private abbrev baseEquiv (a : BundleCoordinates B z) :=
  (tangentStructure S).fiberCoordinates.equiv a.base a.baseSmooth z.proj a.inBase

private abbrev totalEquiv (a : BundleCoordinates B z) :=
  (tangentStructure B.totalManifold).fiberCoordinates.equiv (totalChart a)
    (totalChart_mem a) z (totalChart_source a)

private abbrev frameEquiv (a : BundleCoordinates B z) :=
  ((frame a).basis ⟨z.proj, a.inTrivialization⟩).equivFun

private def connectionTerm (a : BundleCoordinates B z) :
    TangentSpace S z.proj →ₗ[ℝ] Euclidean r :=
  LinearMap.pi fun i => ∑ j : Fin r,
    (frameEquiv a z.snd j) • connectionForm C (frame a)
      ⟨z.proj, a.inTrivialization⟩ i j

private theorem connectionTerm_apply (a : BundleCoordinates B z) (x : TangentSpace S z.proj) :
    connectionTerm C a x = (connectionMatrix C (frame a)
      ⟨z.proj, a.inTrivialization⟩ x).mulVec (frameEquiv a z.snd) := by
  funext i
  simp only [connectionTerm, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, connectionMatrix]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private def shear (a : BundleCoordinates B z) :
    (TangentSpace S z.proj × Euclidean r) ≃ₗ[ℝ]
      (TangentSpace S z.proj × Euclidean r) where
  toFun q := (q.1, q.2 + connectionTerm C a q.1)
  invFun q := (q.1, q.2 - connectionTerm C a q.1)
  left_inv q := by simp
  right_inv q := by simp
  map_add' q r := by
    apply Prod.ext
    · rfl
    · change (q.2 + r.2) + connectionTerm C a (q.1 + r.1) =
        (q.2 + connectionTerm C a q.1) + (r.2 + connectionTerm C a r.1)
      rw [map_add]
      abel
  map_smul' k q := by
    apply Prod.ext
    · rfl
    · change k • q.2 + connectionTerm C a (k • q.1) =
        k • (q.2 + connectionTerm C a q.1)
      rw [map_smul, smul_add]

private def splitInChart (a : BundleCoordinates B z) : TangentSpace B.totalManifold z ≃ₗ[ℝ] (TangentSpace S z.proj × E z.proj) :=
  (totalEquiv a).trans
    (B.coordinates.linearEquiv.symm.toLinearEquiv.trans
      (((baseEquiv a).symm.prodCongr (LinearEquiv.refl ℝ _)).trans
        ((shear C a).trans ((LinearEquiv.refl ℝ _).prodCongr (frameEquiv a).symm))))

private theorem frameCoordinates_eq (a : BundleCoordinates B z)
    (q : TotalSpace (Euclidean r) E) (hq : q.proj ∈ B.baseSet a.index) :
    ((frame a).basis ⟨q.proj, hq⟩).equivFun q.snd =
      ((B.trivialization a.index) q).2 := by
  change ((Pi.basisFun ℝ (Fin r)).map
    (B.fiberCoordinates a.index q.proj hq).symm).equivFun q.snd = _
  rw [Module.Basis.map_equivFun, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    Pi.basisFun_equivFun, LinearEquiv.refl_apply]
  rfl

private theorem deriv_fst {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {c : ℝ → X × Y} {v : X × Y} {t : ℝ}
    (hc : HasDerivAt c v t) : HasDerivAt (fun s => (c s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ X Y).hasFDerivAt.comp_hasDerivAt t hc

private theorem deriv_snd {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {c : ℝ → X × Y} {v : X × Y} {t : ℝ}
    (hc : HasDerivAt c v t) : HasDerivAt (fun s => (c s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ X Y).hasFDerivAt.comp_hasDerivAt t hc

private theorem chartVelocity {c : ℝ → TotalSpace (Euclidean r) E} {t : ℝ}
    {v : TangentSpace B.totalManifold (c t)} (a : BundleCoordinates B (c t))
    (hv : HasVelocityWithinAt B.totalManifold c univ t v) :
    HasVelocityWithinAt S (fun s => (c s).proj) univ t (splitInChart C a v).1 ∧
    HasCovariantDerivativeAt (B := B) C
      (fun s => (c s).proj) (fun s => (c s).snd) t (splitInChart C a v).2 := by
  let p : ℝ → M := fun s => (c s).proj
  let y := B.coordinates.linearEquiv.symm (totalEquiv a v)
  have hp : ContinuousAt p t :=
    (B.projection_smooth (c t)).1.comp (by simpa only [continuousWithinAt_univ] using hv.1)
  have hU : IsOpen (B.baseSet a.index) :=
    B.trivialization_baseSet a.index ▸ (B.trivialization a.index).open_baseSet
  have hn : ∀ᶠ s in 𝓝 t, p s ∈ B.baseSet a.index := hp (hU.mem_nhds a.inTrivialization)
  have hd := CurveCovariantDerivative.velocity_coordinates hv (mem_univ t)
    (totalChart a) (totalChart_mem a) (totalChart_source a)
  rw [hasDerivWithinAt_univ] at hd
  have hd' : HasDerivAt
      (fun s => B.coordinates.linearEquiv.symm ((totalChart a) (c s)).val) y t :=
    B.coordinates.linearEquiv.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
  have he : (fun s => B.coordinates.linearEquiv.symm ((totalChart a) (c s)).val) =ᶠ[𝓝 t]
      (fun s => ((a.base (p s)).val, coefficientsAlong (frame a) p (fun s => (c s).snd) s)) := by
    filter_upwards [hn] with s hs
    rw [bundleChart_val _ _ _ _ (B.trivialization_baseSet a.index ▸ hs),
      ContinuousLinearEquiv.symm_apply_apply,
      CurveCovariantDerivative.coefficientsAlong_of_mem _ _ _ _ hs, frameCoordinates_eq]
  have hpair := hd'.congr_of_eventuallyEq he.symm
  have hb : HasVelocityWithinAt S p univ t (splitInChart C a v).1 := by
    refine ⟨hp.continuousWithinAt, a.base, a.baseSmooth, a.inBase, ?_⟩
    change HasDerivWithinAt (fun s => (a.base (p s)).val)
      (baseEquiv a ((baseEquiv a).symm y.1)) univ t
    rw [LinearEquiv.apply_symm_apply]
    exact (deriv_fst hpair).hasDerivWithinAt
  refine ⟨hb, (splitInChart C a v).1, hb, B.baseSet a.index, hU,
    frame a, a.inTrivialization, y.2, (deriv_snd hpair).hasDerivWithinAt, ?_⟩
  change (frameEquiv a).symm (y.2 + connectionTerm C a ((baseEquiv a).symm y.1)) = _
  rw [connectionTerm_apply C]
  unfold frameDerivative
  rw [CurveCovariantDerivative.coefficientsAlong_of_mem (frame a)
    (fun s => (c s).proj) (fun s => (c s).snd) t a.inTrivialization]
  rfl

variable (B) in
private def selectedCoordinates (z : TotalSpace (Euclidean r) E) : BundleCoordinates B z :=
  Classical.choice (by
    obtain ⟨i, hi⟩ := B.covers z.proj
    obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 z.proj
    exact ⟨⟨i, e, he, hi, hp⟩⟩)

end BundleCoordinates

variable {D} {z : NormalVector D}

theorem splitting_exists : SplittingExistsType.{u} := by
  intro n m M N _ _ S T f g h D
  let L : Splitting D := fun z => splitInChart (normalConnection D) (selectedCoordinates (bundle D) z)
  refine ⟨L, ?_, fun c t v hv => (chartVelocity (normalConnection D) (selectedCoordinates (bundle D) (c t)) hv).2⟩
  intro z v
  obtain ⟨c, hz, _, hv⟩ := realize D z v
  have hh (q : NormalVector D) (w : NormalTangent D q)
      (hq : c 0 = q) (hw : HasVelocityWithinAt (normalManifold D) c univ 0 (hq.symm ▸ w)) :
      (L q w).1 = differential (normalManifold D) S _ (bundle D).projection_smooth q w := by
    subst q
    exact CurveCovariantDerivative.velocity_unique (mem_univ 0) uniqueDiffWithinAt_univ
      (chartVelocity (normalConnection D) (selectedCoordinates (bundle D) (c 0)) hw).1
      (GaussLemma.velocity_smooth_postcomposition _ (bundle D).projection_smooth (mem_univ 0) hw)
  exact hh z v hz hv

variable (D)

theorem ambient_derivative : AmbientDerivativeType.{u} := by
  intro n m M N _ _ S T f g h D L hL c t v hv
  obtain ⟨C, hC, _⟩ := Geo0702.leviCivita_exists_unique g
  let p : ℝ → M := fun s => (c s).proj
  have hbase : HasVelocityWithinAt S p univ t (L (c t) v).1 := by
    rw [hL.1]
    exact GaussLemma.velocity_smooth_postcomposition _ (bundle D).projection_smooth (mem_univ _) hv
  have hzero : HasCovariantDerivativeAt C p (fun _ => 0) t 0 := by
    obtain ⟨U, hU, hp, ⟨e⟩⟩ := SmoothManifolds.ConstantRankBundles.exists_localFrame
      (tangentBundle S) (p t)
    refine ⟨_, hbase, U, hU, e, hp, 0, ?_, ?_⟩
    · have heq : (coefficientsAlong e p (fun _ => 0)) = fun _ => 0 := by
        funext s
        unfold coefficientsAlong
        split <;> simp only [map_zero]
      rw [heq]
      exact (hasDerivAt_const t (0 : Euclidean n)).hasDerivWithinAt
    · simp only [frameDerivative, coefficientsAlong, dite_eq_left hp, map_zero, Matrix.mulVec_zero, add_zero]
  have ha := Geo0702.Immersion.ImmersionGeometry.gaussWeingarten_along
    D.geometry C hC p univ t (mem_univ _) (uniqueDiffWithinAt_univ)
    _ hbase (fun _ => 0) (fun s => (c s).snd) 0 _ hzero (hL.2 c t v hv)
  rw [map_tangent_sub (i := D.immersion)] at ha
  simpa only [p, Function.comp_def, map_zero, zero_add, add_zero, Submodule.coe_zero] using ha

variable {D}

private theorem continuous_of_chart {X : Type*} [TopologicalSpace X] {q : X}
    {k : ModelChart (n + (m - n)) .euclidean (NormalVector D)}
    {φ : X → NormalVector D} (hk : φ q ∈ k.source)
    (hnear : ∀ᶠ s in 𝓝 q, φ s ∈ k.source)
    (hc : ContinuousAt (fun s => (k (φ s)).val) q) : ContinuousAt φ q := by
  have hc' : ContinuousAt (fun s => k (φ s)) q :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hc
  have hcomp : ContinuousAt (fun s => k.symm (k (φ s))) q :=
    ContinuousAt.comp (f := fun s => k (φ s)) (k.symm.continuousAt (k.map_source hk)) hc'
  exact hcomp.congr (hnear.mono fun s hs => k.left_inv hs)

private theorem scale_in_chart (a : BundleCoordinates (bundle D) z) (r : ℝ)
    (q : NormalVector D) (hq : q ∈ (totalChart a).source) :
    ((totalChart a) (fiberScale D r q)).val =
      (bundle D).coordinates.linearEquiv
        (((bundle D).coordinates.linearEquiv.symm ((totalChart a) q).val).1,
          r • ((bundle D).coordinates.linearEquiv.symm ((totalChart a) q).val).2) := by
  have hq' := ((mem_bundleChart_source _ _ _ _).mp hq).1
  let i := a.index
  let E := (bundle D).trivialization i
  let : E.IsLinear ℝ := (bundle D).linear i
  change ((bundleChart (bundle D).coordinates E a.base) (fiberScale D r q)).val =
    (bundle D).coordinates.linearEquiv
      (((bundle D).coordinates.linearEquiv.symm ((bundleChart (bundle D).coordinates E a.base) q).val).1,
        r • ((bundle D).coordinates.linearEquiv.symm ((bundleChart (bundle D).coordinates E a.base) q).val).2)
  rw [bundleChart_val _ E _ (fiberScale D r q) hq', bundleChart_val _ E _ q hq',
    ContinuousLinearEquiv.symm_apply_apply]
  congr 1
  change ((a.base q.proj).val, (E ⟨q.proj, r • q.snd⟩).2) =
    ((a.base q.proj).val, r • (E ⟨q.proj, q.snd⟩).2)
  rw [← E.linearEquivAt_apply (R := ℝ) q.proj hq',
    ← E.linearEquivAt_apply (R := ℝ) q.proj hq', map_smul]

private theorem scale_mem_chart (a : BundleCoordinates (bundle D) z) (r : ℝ)
    {q : NormalVector D} (hq : q ∈ (totalChart a).source) :
    fiberScale D r q ∈ (totalChart a).source :=
  (mem_bundleChart_source _ _ _ _).mpr ((mem_bundleChart_source _ _ _ q).mp hq)

private theorem scale_smooth (r : ℝ) : IsSmoothMap (normalManifold D) (normalManifold D) (fiberScale D r) := by
  intro z
  let a := selectedCoordinates (bundle D) z
  let k := totalChart a
  have hz : z ∈ k.source := totalChart_source a
  have hzr := scale_mem_chart a r hz
  let F : Euclidean (n + (m - n)) → Euclidean (n + (m - n)) := fun y =>
    (bundle D).coordinates.linearEquiv (((bundle D).coordinates.linearEquiv.symm y).1,
      r • ((bundle D).coordinates.linearEquiv.symm y).2)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    (bundle D).coordinates.linearEquiv.contDiff.comp
      ((bundle D).coordinates.linearEquiv.symm.contDiff.fst.prodMk
        ((bundle D).coordinates.linearEquiv.symm.contDiff.snd.const_smul r))
  have hnear : ∀ᶠ q in 𝓝 z, q ∈ k.source := k.open_source.mem_nhds hz
  have he : (fun q => F (k q).val) =ᶠ[𝓝 z]
      (fun q => (k (fiberScale D r q)).val) :=
    hnear.mono fun q hq => (scale_in_chart a r q hq).symm
  have hc := (hF.continuous.continuousAt.comp
    (continuous_subtype_val.continuousAt.comp (k.continuousAt hz))).congr he
  have hc' := continuous_of_chart hzr
    (hnear.mono fun q hq => scale_mem_chart a r hq) hc
  exact (SmoothManifolds.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
    (normalManifold D).smoothStructure.property.1 (normalManifold D).smoothStructure.property.1 (fiberScale D r) z).mpr
    ⟨hc', k, totalChart_mem a, k, totalChart_mem a, hz, hzr,
      univ, isOpen_univ, mem_univ _, F, hF.contDiffOn, he⟩

theorem scaling_differential : ScalingDifferentialType.{u} := by
  intro n m M N _ _ S T f g h D L hL r
  refine ⟨scale_smooth (D := D) r, ?_⟩
  intro z v
  obtain ⟨c, hz, _, hv⟩ := realize D z v
  have hc (q : NormalVector D) (w : NormalTangent D q)
      (hq : c 0 = q) (hw : HasVelocityWithinAt (normalManifold D) c univ 0 (hq.symm ▸ w)) :
      L (fiberScale D r q) (differential (normalManifold D) (normalManifold D) _ (scale_smooth (D := D) r) q w) =
        ((L q w).1, r • (L q w).2) := by
    subst q
    have hscale := GaussLemma.velocity_smooth_postcomposition _ (scale_smooth (D := D) r) (mem_univ 0) hw
    apply Prod.ext
    · rw [hL.1, hL.1]
      exact CurveCovariantDerivative.velocity_unique (mem_univ 0) uniqueDiffWithinAt_univ
        (GaussLemma.velocity_smooth_postcomposition _ (bundle D).projection_smooth (mem_univ 0) hscale)
        (GaussLemma.velocity_smooth_postcomposition _ (bundle D).projection_smooth (mem_univ 0) hw)
    · have hd := CurveCovariantDerivative.derivative_smul (normalConnection D)
        (hL.2 c 0 w hw) ((hasDerivAt_const (0 : ℝ) r).hasDerivWithinAt)
      simp only [zero_smul, zero_add] at hd
      exact CurveCovariantDerivative.covariantDerivative_unique (normalConnection D)
        (mem_univ 0) uniqueDiffWithinAt_univ (hL.2 (fiberScale D r ∘ c) 0 _ hscale) hd
  exact hc z v hz hv

private theorem length_derivative {L : Splitting D} (hL : IsSplitting D L)
    {c : ℝ → NormalVector D} {t : ℝ} {v : NormalTangent D (c t)}
    (hv : HasVelocityWithinAt (normalManifold D) c univ t v) :
    HasDerivAt (squaredLength D ∘ c)
      (2 * pairing h (f (c t).proj) (c t).snd.val (L (c t) v).2.val) t := by
  let a : ℝ → M := fun s => (c s).proj
  let ξ : (s : ℝ) → _ := fun s => (c s).snd
  let w := (L (c t) v).2
  let H := D.geometry.normalMetric
  have hξ : HasCovariantDerivativeAt (B := bundle D) (normalConnection D) a ξ t w := hL.2 c t v hv
  have hfun : (fun s => H.form (a s) (ξ s) (ξ s)) = squaredLength D ∘ c := by
    funext s
    exact D.geometry.normalForm (a s) (ξ s) (ξ s)
  have hsum : H.form (a t) w (ξ t) + H.form (a t) (ξ t) w =
      2 * pairing h (f (c t).proj) (c t).snd.val w.val := by
    calc
      _ = 2 * H.form (a t) (ξ t) w := by rw [H.symmetric (a t) w (ξ t), two_mul]
      _ = _ := congrArg (fun b : ℝ => 2 * b) (D.geometry.normalForm (a t) (ξ t) w)
  have hd : HasDerivWithinAt (fun s => H.form (a s) (ξ s) (ξ s))
      (H.form (a t) w (ξ t) + H.form (a t) (ξ t) w) univ t :=
    ParallelTransport.metric_pairing_deriv (B := bundle D) (normalConnection D) H
      D.geometry.normalMetricCompatible (c := a) (f := ξ) (g := ξ)
      (mem_univ t) uniqueDiffWithinAt_univ hξ hξ
  rw [hfun, hsum, hasDerivWithinAt_univ] at hd
  exact hd

private theorem length_contDiffAt {c : ℝ → NormalVector D} {t : ℝ}
    (a : BundleCoordinates (bundle D) (c t)) (hc : ContinuousAt c t)
    (hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => ((totalChart a) (c s)).val) t) :
    ContDiffAt ℝ (⊤ : ℕ∞) (squaredLength D ∘ c) t := by
  classical
  let p : ℝ → M := fun s => (c s).proj
  let A := (bundle D).coordinates.linearEquiv
  let y : ℝ → Euclidean n × Euclidean (m - n) :=
    fun s => A.symm ((totalChart a) (c s)).val
  let H := D.geometry.normalMetric
  let e (j : Fin (m - n)) (q : M) := ((bundle D).trivialization a.index).symm q (Pi.single j 1)
  have hy : ContDiffAt ℝ (⊤ : ℕ∞) y t := A.symm.contDiff.contDiffAt.comp t hs
  have hp : ContinuousAt p t := ((bundle D).projection_smooth (c t)).1.comp hc
  have hnear : ∀ᶠ s in 𝓝 t, (c s) ∈ (totalChart a).source :=
    hc ((totalChart a).open_source.mem_nhds (totalChart_source a))
  have hcoords : ∀ᶠ s in 𝓝 t,
      y s = ((a.base (p s)).val, (((bundle D).trivialization a.index) (c s)).2) := by
    filter_upwards [hnear] with s hs'
    change A.symm ((totalChart a) (c s)).val = _
    rw [bundleChart_val _ _ _ _ ((mem_bundleChart_source _ _ _ _).mp hs').1,
      ContinuousLinearEquiv.symm_apply_apply]
  have hx : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (a.base (p s)).val) t :=
    hy.fst.congr_of_eventuallyEq (hcoords.mono fun s hs' => (congrArg Prod.fst hs').symm)
  have hgram (j k : Fin (m - n)) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun s => H.form (p s) (e j (p s)) (e k (p s))) t := by
    obtain ⟨W, hW, hpt, F, hF, heq⟩ :=
      H.smooth a.index j k (p t) a.inTrivialization |>.2 a.base a.baseSmooth a.inBase
    exact ((hF.contDiffAt (hW.mem_nhds hpt)).comp t hx).congr_of_eventuallyEq
      (heq.symm.comp_tendsto hp)
  have hsum : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun s => ∑ j : Fin (m - n), ∑ k : Fin (m - n),
        (y s).2 j * (y s).2 k * H.form (p s) (e j (p s)) (e k (p s))) t := by
    apply ContDiffAt.sum
    intro j _
    apply ContDiffAt.sum
    intro k _
    exact (((contDiffAt_pi.mp hy.snd) j).mul ((contDiffAt_pi.mp hy.snd) k)).mul (hgram j k)
  apply hsum.congr_of_eventuallyEq
  apply Filter.EventuallyEq.symm
  filter_upwards [hnear, hcoords] with s hs' hy'
  have hbase : p s ∈ (bundle D).baseSet a.index :=
    ((bundle D).trivialization_baseSet a.index) ▸ ((mem_bundleChart_source _ _ _ _).mp hs').1
  let E := (bundle D).fiberCoordinates a.index (p s) hbase
  have hvec : (∑ j : Fin (m - n), (y s).2 j • e j (p s)) = (c s).snd := by
    apply E.injective
    simp only [map_sum, map_smul]
    have hej (j : Fin (m - n)) : E (e j (p s)) = Pi.single j 1 := by
      change E (E.symm (Pi.single j 1)) = _
      exact E.apply_symm_apply _
    simp_rw [hej]
    have hr : E (c s).snd = (y s).2 := (congrArg Prod.snd hy').symm
    rw [hr]
    simpa only [Pi.basisFun_apply, Pi.basisFun_equivFun, LinearEquiv.refl_apply] using
      ((Pi.basisFun ℝ (Fin (m - n))).sum_equivFun (y s).2)
  change _ = pairing h (f (p s)) (c s).snd.val (c s).snd.val
  rw [show pairing h (f (p s)) (c s).snd.val (c s).snd.val =
      H.form (p s) (c s).snd (c s).snd from D.geometry.normalForm _ _ _ |>.symm,
    ← hvec]
  rw [LinearMap.map_sum₂ (H.form (p s))]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
  ring

private theorem normalize_curve {L : Splitting D} (hL : IsSplitting D L)
    (c : ℝ → NormalVector D) (v : NormalTangent D (c 0))
    (hv : HasVelocityWithinAt (normalManifold D) c univ 0 v)
    (a : BundleCoordinates (bundle D) (c 0))
    (hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => ((totalChart a) (c s)).val) 0)
    (hunit : squaredLength D (c 0) = 1)
    (hperp : pairing h (f (c 0).proj) (c 0).snd.val (L (c 0) v).2.val = 0) :
    ∃ b : ℝ → NormalVector D, ∃ hb : b 0 = c 0,
      SmoothGerm D b 0 ∧ HasVelocityWithinAt (normalManifold D) b univ 0 (hb.symm ▸ v) ∧
      ∀ᶠ s in 𝓝 0, squaredLength D (b s) = 1 := by
  let k := totalChart a
  let len := squaredLength D ∘ c
  let scale : ℝ → ℝ := fun s => (Real.sqrt (len s))⁻¹
  let b : ℝ → NormalVector D := fun s => fiberScale D (scale s) (c s)
  have h0 : scale 0 = 1 := by simp [scale, len, hunit]
  have hb : b 0 = c 0 := by simp [b, fiberScale, h0]
  have hcc : ContinuousAt c 0 := by simpa only [continuousWithinAt_univ] using hv.1
  have hnear : ∀ᶠ s in 𝓝 0, c s ∈ k.source := hcc (k.open_source.mem_nhds (totalChart_source a))
  have hbmem : b 0 ∈ k.source := scale_mem_chart a _ (totalChart_source a)
  have hn := length_contDiffAt a hcc hc
  have hp : 0 < len 0 := by simp [len, hunit]
  have hdiff : HasDerivAt len 0 0 := by
    simpa only [hperp, mul_zero] using length_derivative hL hv
  have hsd : HasDerivAt scale 0 0 := by
    simpa [scale] using (hdiff.sqrt hp.ne').fun_inv (Real.sqrt_pos.2 hp).ne'
  have hsc : ContDiffAt ℝ (⊤ : ℕ∞) scale 0 :=
    (hn.sqrt hp.ne').inv (Real.sqrt_pos.2 hp).ne'
  let A := (bundle D).coordinates.linearEquiv
  let y := fun s => A.symm (k (c s)).val
  have heq : (fun s => A ((y s).1, scale s • (y s).2)) =ᶠ[𝓝 0]
      (fun s => (k (b s)).val) :=
    hnear.mono fun s hs => (scale_in_chart a (scale s) (c s) hs).symm
  have hys : ContDiffAt ℝ (⊤ : ℕ∞) y 0 := A.symm.contDiff.contDiffAt.comp 0 hc
  have hbs : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (k (b s)).val) 0 :=
    (A.contDiff.contDiffAt.comp 0 (hys.fst.prodMk (hsc.smul hys.snd))).congr_of_eventuallyEq heq.symm
  have hbc := continuous_of_chart hbmem (hnear.mono fun s hs => scale_mem_chart a _ hs)
    hbs.continuousAt
  refine ⟨b, hb, ⟨hbc, k, totalChart_mem a, hbmem, hbs⟩, ?_, ?_⟩
  · refine ⟨hbc.continuousWithinAt, k, totalChart_mem a, hbmem, ?_⟩
    have he : (tangentStructure (normalManifold D)).fiberCoordinates.equiv k (totalChart_mem a) (b 0)
        hbmem (hb.symm ▸ v) = totalEquiv a v := by
      have aux (q : NormalVector D) (hq : q = c 0) (h : q ∈ k.source) :
          (tangentStructure (normalManifold D)).fiberCoordinates.equiv k
            (totalChart_mem a) q h (hq.symm ▸ v) = totalEquiv a v := by
        subst q
        rfl
      exact aux (b 0) hb hbmem
    rw [he]
    have hd := CurveCovariantDerivative.velocity_coordinates hv (mem_univ 0) k
      (totalChart_mem a) (totalChart_source a)
    rw [hasDerivWithinAt_univ] at hd
    let w := A.symm (totalEquiv a v)
    have hy' : HasDerivAt y w 0 :=
      A.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd
    have hprod := (deriv_fst hy').prodMk (hsd.smul (deriv_snd hy'))
    simp only [zero_smul, h0, one_smul, add_zero] at hprod
    exact ((A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hprod).congr_deriv
      (A.apply_symm_apply _)).congr_of_eventuallyEq heq.symm |>.hasDerivWithinAt
  · filter_upwards [hn.continuousAt (Ioi_mem_nhds hp)] with s hs
    have hsq : (Real.sqrt (len s)) ^ 2 = len s := Real.sq_sqrt hs.le
    have hne : Real.sqrt (len s) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
    change pairing h (f (c s).proj) (scale s • (c s).snd).val (scale s • (c s).snd).val = 1
    simp only [Submodule.coe_smul, LinearMap.BilinForm.smul_left,
      LinearMap.BilinForm.smul_right, smul_eq_mul]
    change (Real.sqrt (len s))⁻¹ * ((Real.sqrt (len s))⁻¹ * len s) = 1
    calc
      (Real.sqrt (len s))⁻¹ * ((Real.sqrt (len s))⁻¹ * len s) =
          (Real.sqrt (len s))⁻¹ * ((Real.sqrt (len s))⁻¹ * (Real.sqrt (len s)) ^ 2) :=
        congrArg (fun a => (Real.sqrt (len s))⁻¹ * ((Real.sqrt (len s))⁻¹ * a)) hsq.symm
      _ = 1 := by field_simp

theorem unit_constraint : UnitConstraintType.{u} := by
  intro n m M N _ _ S T f g h D L hL
  refine ⟨fun c t v hv => length_derivative hL hv, ?_⟩
  intro z hz v
  constructor
  · intro hperp
    let a := selectedCoordinates (bundle D) z
    obtain ⟨c, hc, _, hcs, hv⟩ :=
      realizeInChart D z v (totalChart a) (totalChart_mem a) (totalChart_source a)
    have aux (q : NormalVector D) (w : NormalTangent D q)
        (hq : c 0 = q) (hw : HasVelocityWithinAt (normalManifold D) c univ 0 (hq.symm ▸ w))
        (ha : BundleCoordinates (bundle D) q)
        (hsm : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => ((totalChart ha) (c s)).val) 0)
        (hu : squaredLength D q = 1)
        (hp : pairing h (f q.proj) q.snd.val (L q w).2.val = 0) :
        ∃ b : ℝ → NormalVector D, ∃ hb : b 0 = q, SmoothGerm D b 0 ∧
          HasVelocityWithinAt (normalManifold D) b univ 0 (hb.symm ▸ w) ∧
          ∀ᶠ s in 𝓝 0, squaredLength D (b s) = 1 := by
      subst q
      exact normalize_curve hL c w hw ha hsm hu hp
    exact aux z v hc hv a hcs hz hperp
  · rintro ⟨c, hc, _, hv, hunit⟩
    have aux (q : NormalVector D) (w : NormalTangent D q) (hq : c 0 = q)
        (hw : HasVelocityWithinAt (normalManifold D) c univ 0 (hq.symm ▸ w)) :
        pairing h (f q.proj) q.snd.val (L q w).2.val = 0 := by
      subst q
      have hd := length_derivative hL hw
      have hconst := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hunit
      exact (mul_eq_zero.mp (hd.unique hconst)).resolve_left (by norm_num)
    exact aux z v hc hv

end Geo0702.Focal.NormalSplitting
