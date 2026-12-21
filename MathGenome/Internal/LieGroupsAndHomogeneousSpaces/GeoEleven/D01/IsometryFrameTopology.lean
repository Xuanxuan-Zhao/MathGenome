import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IsometryFrameTopology
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.FrameInterpolation
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IsometryRigidity
import Batteries.Tactic.OpenPrivate

open scoped Manifold ContDiff Topology Bundle
open Set Filter Bundle Topology
open Specs.GeoEleven.FrameCharts Specs.GeoEleven.IsometryFrames
open Specs.GeoEleven.FrameInterpolation Specs.GeoEleven.IsometryFrameTopology
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.LeviCivitaBasic
open Specs.GeoEleven.NormalCoordinates

namespace GeoEleven
namespace IsometryFrameTopology

noncomputable section

open private hom_coordinates from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.FrameCharts
open private exp_natural from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.FrameInterpolation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "IE" => 𝓘(ℝ, E)
local notation "TM" => TangentBundle IE M
local notation "Metric" => RiemannianMetricData (M := M) IE
local notation "Conn" => AffineConnectionValue (M := M) IE

variable {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)} {h : IsOpen (frameSet E M)}

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] in
private theorem gram_preserved (u : frameOpen h) (f : isometryGroup g) :
    frameJet u f ∈ gramFrameSet g u := by
  intro a b
  exact congrArg (fun B : TangentBilinearForm (M := M) IE =>
    B u.val.1 (u.val.2 a) (u.val.2 b)) f.property

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] in
private theorem continuous_eval_iso (x : M) :
    Continuous (fun f : isometryGroup g => f.val x) :=
  (continuous_eval_const (F := C(M, M)) x).comp
    (show Continuous (isometryContinuousMap (g := g)) from continuous_induced_dom)

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] in
private theorem small_tangent (g : Metric) {p : M} (v : TangentSpace IE p)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ Real.sqrt (g.inner p (δ • v) (δ • v)) < r := by
  have hc : Continuous (fun t : ℝ => Real.sqrt (g.inner p (t • v) (t • v))) := by
    have hs : Continuous (fun t : ℝ => t * (t * g.inner p v v)) :=
      continuous_id.mul (continuous_id.mul continuous_const)
    simpa only [map_smul, smul_apply, smul_eq_mul, Function.comp_def] using Real.continuous_sqrt.comp hs
  have he : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), Real.sqrt (g.inner p (δ • v) (δ • v)) < r :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using hr)
  let : NeBot (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) := nhdsGT_neBot _
  exact ((he.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).and
    self_mem_nhdsWithin).exists.imp
    (fun δ hδ => ⟨hδ.2, hδ.1⟩)

private theorem continuous_scaled_column (C : Conn) (hC : IsLeviCivitaValue g C)
    (u : frameOpen h) (f₀ : isometryGroup g) (a : E) :
    ∃ δ : ℝ, 0 < δ ∧ ContinuousAt (fun f : isometryGroup g =>
      (⟨(frameJet u f).val.1, δ • (frameJet u f).val.2 a⟩ : TM)) f₀ := by
  -- Choose a short displacement that fits both moving normal charts.
  let p := u.val.1
  obtain ⟨bp, Up, rp, _, hp, hrp, _, _, hbp, _, hballp⟩ :=
    NormalCoordinates.movingInverse g C hC p
  obtain ⟨b, U, r, hU, hq, hr, _, _, _, hb, hball⟩ :=
    NormalCoordinates.movingInverse g C hC (f₀.val p)
  obtain ⟨δ, hδ, hs⟩ := small_tangent g (u.val.2 a) (lt_min hrp hr)
  let v : TangentSpace IE p := δ • u.val.2 a
  have hpv : (⟨p, v⟩ : TM) ∈ bp.source := by
    have hv : (tangentSpaceCastModel IE p) v ∈ tangentBall g p rp := by
      simpa only [tangentBall, mem_ofPred_eq, ContinuousLinearEquiv.symm_apply_apply]
        using hs.trans_le (min_le_left rp r)
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hballp p hp _ hv
  let x := expAt C p v
  let A (f : isometryGroup g) : TM :=
    ⟨(frameJet u f).val.1, δ • (frameJet u f).val.2 a⟩
  let B (f : isometryGroup g) : M × M := (f.val p, f.val x)
  have hB : Continuous B := (continuous_eval_iso p).prodMk (continuous_eval_iso x)
  -- The Gram identity keeps the transported displacement inside the target chart.
  have hrecover (f : isometryGroup g) (hf : f.val p ∈ U) :
      A f ∈ b.source ∧ b (A f) = B f := by
    let q := (frameJet u f).val.1
    let w : TangentSpace IE q := δ • (frameJet u f).val.2 a
    have hgram : g.inner q w w = g.inner p v v := by
      simpa only [q, w, p, v, map_smul] using gram_preserved u f (δ • a) (δ • a)
    have hs' : Real.sqrt (g.inner q w w) < r := by
      rw [hgram]
      exact hs.trans_le (min_le_right rp r)
    have hw : A f ∈ b.source := by
      let L := tangentSpaceCastModel IE q
      have hh : L w ∈ tangentBall g q r := by
        change Real.sqrt (g.inner q (L.symm (L w)) (L.symm (L w))) < r
        rw [L.symm_apply_apply]
        exact hs'
      have hmem := hball q hf (L w) hh
      change (⟨q, L.symm (L w)⟩ : TM) ∈ b.source at hmem
      rw [L.symm_apply_apply] at hmem
      exact hmem
    refine ⟨hw, (hb hw).trans (Prod.ext rfl ?_)⟩
    change expAt C (f.val p) (δ • (mfderiv IE IE f.val p (u.val.2 a))) = f.val x
    rw [← map_smul]
    exact exp_natural g C hC f p v (hbp hpv)
  obtain ⟨hsrc, heq⟩ := hrecover f₀ hq
  have hbtarget : B f₀ ∈ b.target := heq ▸ b.map_source hsrc
  have hlog : ContinuousAt (fun f => b.symm (B f)) f₀ :=
    (b.symm.toOpenPartialHomeomorph.continuousOn.continuousAt (b.open_target.mem_nhds hbtarget)).comp
      hB.continuousAt
  refine ⟨δ, hδ, hlog.congr_of_eventuallyEq ?_⟩
  filter_upwards [(continuous_eval_iso (g := g) p).continuousAt.preimage_mem_nhds
    (hU.mem_nhds hq)] with f hf
  obtain ⟨hsf, hef⟩ := hrecover f hf
  exact (hef ▸ b.left_inv hsf).symm

private theorem continuous_frameJet (u : frameOpen h) :
    Continuous (frameJet (g := g) u) := by
  apply IsInducing.subtypeVal.continuous_iff.mpr
  apply continuous_iff_continuousAt.mpr
  intro f₀
  let J (f : isometryGroup g) := (frameJet u f).val
  change ContinuousAt J f₀
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(continuous_eval_iso u.val.1).continuousAt, ?_⟩
  let q := (J f₀).1
  simp only [hom_trivializationAt_apply, hom_coordinates]
  apply continuousAt_clm_apply.mpr
  intro a
  obtain ⟨C, hC, _⟩ := LeviCivitaBasic.existsUnique g
  obtain ⟨δ, hδ, hA⟩ := continuous_scaled_column C hC u f₀ a
  have hcol := (FiberBundle.continuousAt_totalSpace E _).mp hA |>.2
  let t := trivializationAt E (TangentSpace IE) q
  have hbase : ∀ᶠ f : isometryGroup g in 𝓝 f₀, f.val u.val.1 ∈ t.baseSet :=
    (continuous_eval_iso (g := g) u.val.1).continuousAt.preimage_mem_nhds
      (t.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' q))
  apply (continuousAt_const.smul hcol : ContinuousAt (fun f => δ⁻¹ • _) f₀).congr_of_eventuallyEq
  filter_upwards [hbase] with f hf
  let y := (J f).1
  let w := (J f).2 a
  change (t.continuousLinearMapAt ℝ y) w =
    δ⁻¹ • (t (⟨y, δ • w⟩ : TM)).2
  have hw := t.continuousLinearMapAt_apply_of_mem (R := ℝ)
    (show y ∈ t.baseSet from hf) (δ • w)
  rw [← hw, map_smul, inv_smul_smul₀ hδ.ne']

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] in
private theorem frameJet_one (u : frameOpen h) : frameJet (g := g) u 1 = u := by
  apply Subtype.ext
  change (⟨u.val.1, (mfderiv IE IE id u.val.1).comp u.val.2⟩ : FrameHom E M) = u.val
  rw [mfderiv_id, ContinuousLinearMap.id_comp]

omit [T2Space M] [SecondCountableTopology M] in
private theorem frameJet_mul (u : frameOpen h) (f k : isometryGroup g) :
    frameJet u (f * k) = frameJet (frameJet u k) f :=
  FrameCharts.pushFrame_comp h k.val f.val u
    (k.val.contMDiff.mdifferentiableAt (by simp))
    (f.val.contMDiff.mdifferentiableAt (by simp)) _ _ _

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] in
private theorem continuous_left_mul (f : isometryGroup g) :
    Continuous (fun k : isometryGroup g => f * k) := by
  apply (show IsInducing (isometryContinuousMap (g := g)) from ⟨rfl⟩).continuous_iff.mpr
  have hc : Continuous (isometryContinuousMap (g := g)) := continuous_induced_dom
  exact (ContinuousMap.continuous_postcomp (isometryContinuousMap (g := g) f)
    (X := M)).comp hc

omit [T2Space M] [SecondCountableTopology M] in
private theorem continuous_frame_lift (f : isometryGroup g) :
    Continuous (fun v : frameOpen h => frameJet v f) :=
  (FrameCharts.diffeomorphLift_smooth h f.val
    (fun _ => f.val.isInvertible_mfderiv (by simp))).1.continuous

variable [ConnectedSpace M]

private theorem tendsto_one_of_frameJet (u : frameOpen h) (l : Filter (isometryGroup g))
    (hl : Tendsto (frameJet u) l (𝓝 u)) : Tendsto id l (𝓝 (1 : isometryGroup g)) := by
  apply (show IsInducing (isometryContinuousMap (g := g)) from ⟨rfl⟩).tendsto_nhds_iff.mpr
  apply ContinuousMap.tendsto_nhds_compactOpen.mpr
  intro K hK W hW hKW
  have hlocal (x : M) (hx : x ∈ K) :
      ∀ᶠ z : frameOpen h × M in 𝓝 (u, x),
        ∀ f : isometryGroup g, frameJet u f = z.1 → f.val z.2 ∈ W := by
    obtain ⟨U, V, Φ, hU, hu, hV, hv, ⟨hΦ, hid, hmatch⟩, _⟩ :=
      FrameInterpolation.localInterpolation g h u x
    have hprod := (hU.prod hV).mem_nhds (show (u, x) ∈ U ×ˢ V from ⟨hu, hv⟩)
    have hc := (hΦ (u, x) ⟨hu, hv⟩).continuousWithinAt.continuousAt hprod
    have hxW : Φ (u, x) ∈ W := by
      rw [hid x hv]
      exact hKW hx
    filter_upwards [hprod, hc.preimage_mem_nhds (hW.mem_nhds hxW)] with z hz hzw f hf
    rw [← hmatch f z.1 (congrArg Subtype.val hf.symm) hz.1 z.2 hz.2]
    exact hzw
  -- Compactness combines the local product neighborhoods into one frame neighborhood.
  have hn : ∀ᶠ v : frameOpen h in 𝓝 u, ∀ x ∈ K,
      ∀ f : isometryGroup g, frameJet u f = v → f.val x ∈ W :=
    hK.eventually_forall_of_forall_eventually (x₀ := u)
      (P := fun v x => ∀ f : isometryGroup g, frameJet u f = v → f.val x ∈ W) hlocal
  exact (hl.eventually hn).mono (fun f hf x hx => hf x hx f rfl)

private theorem le_nhds_of_frameJet (u : frameOpen h) (f₀ : isometryGroup g)
    {l : Filter (isometryGroup g)} (hl : Tendsto (frameJet u) l (𝓝 (frameJet u f₀))) :
    l ≤ 𝓝 f₀ := by
  -- Normalize at the identity by left multiplication.
  let k (f : isometryGroup g) := f₀⁻¹ * f
  have hcomp (f : isometryGroup g) : frameJet u (k f) = frameJet (frameJet u f) f₀⁻¹ :=
    frameJet_mul u _ _
  have h0 : frameJet (frameJet u f₀) f₀⁻¹ = u := by
    rw [← frameJet_mul, inv_mul_cancel, frameJet_one]
  have hn := (continuous_frame_lift (h := h) f₀⁻¹).continuousAt.tendsto.comp hl
  rw [h0] at hn
  have hk : Tendsto (frameJet u) (map k l) (𝓝 u) := by
    rw [tendsto_map'_iff]
    simpa only [Function.comp_def, hcomp] using hn
  have ht := (continuous_left_mul f₀).continuousAt.tendsto.comp (tendsto_one_of_frameJet u _ hk)
  rw [tendsto_map'_iff] at ht
  apply tendsto_id'.mp
  simp only [Function.comp_def, id_eq, k, mul_one, mul_inv_cancel_left] at ht
  exact ht

private theorem frameJet_injective (u : frameOpen h) :
    Function.Injective (frameJet (g := g) u) := by
  intro f k hj
  have jets := congrArg Subtype.val hj
  have hp : f.val u.val.1 = k.val u.val.1 := congrArg TotalSpace.proj jets
  have hd : (show E →L[ℝ] E from (mfderiv IE IE f.val u.val.1).comp u.val.2) =
      (show E →L[ℝ] E from (mfderiv IE IE k.val u.val.1).comp u.val.2) :=
    congrArg (fun z : FrameHom E M => (show E →L[ℝ] E from z.2)) jets
  apply IsometryRigidity.eqOfFirstJet g f k u.val.1 hp
  ext v
  obtain ⟨e, he⟩ := u.property
  obtain ⟨a, ha⟩ := e.surjective v
  have hv := congrArg (fun A : E →L[ℝ] E => A a) hd
  change (show E from mfderiv IE IE f.val u.val.1 (u.val.2 a)) =
    (show E from mfderiv IE IE k.val u.val.1 (u.val.2 a)) at hv
  simpa only [← he, ContinuousLinearEquiv.coe_coe, ha] using! hv

theorem embedding (u : frameOpen h) : IsEmbedding (frameJet (g := g) u) := by
  apply IsEmbedding.mk' _ (frameJet_injective u)
  intro f
  exact le_antisymm (le_nhds_of_frameJet u f (tendsto_comap (f := frameJet u)))
    (tendsto_iff_comap.mp ((continuous_frameJet u).continuousAt.tendsto))

end
end IsometryFrameTopology

theorem isometryFrameEmbedding : isometryFrameEmbeddingType := by
  intro E M _ _ _ _ _ _ _ _ _ g h u
  let hj := IsometryFrameTopology.embedding (g := g) u
  refine ⟨hj, IsometryFrameTopology.gram_preserved u, ?_⟩
  exact IsEmbedding.subtypeVal.of_comp_iff.mp hj

end GeoEleven
