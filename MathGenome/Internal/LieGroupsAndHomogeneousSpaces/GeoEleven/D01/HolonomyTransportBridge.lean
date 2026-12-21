import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.HolonomyTransportBridge
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ParallelTransport
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Set Filter
open scoped ContDiff Manifold Topology
open SmoothManifolds.AtlasData SmoothManifolds.ModelData
open SmoothManifolds.TangentData (curveParameterSet)
open SmoothManifolds.PathIntegration (sub_mapsTo_side)
open SmoothManifolds.PathIntegrationData (sideAt Subdivision SmoothOnInterval)
open P202.CurveData P202.ConnectionData P202.ParallelData
open Specs.GeoEleven.HolonomyDefs Specs.GeoEleven.AffineDefs
open Specs.GeoEleven.HolonomyTransportBridge
open Specs.Geo0702.Core.Geodesics (leviCivitaConnectionValue)
open Specs.Geo0702.Core.TransportData
open GeoEleven.GenomeAtlas GeoEleven.GenomeTangent

namespace GeoEleven.HolonomyTransportBridge

noncomputable section

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem full_eq_restricted : full_eq_restrictedType := by
  intro E H M _ _ _ _ _ I _ _ _ g C hC p
  ext A
  constructor
  · rintro ⟨a, b, γ, hγ⟩
    exact ⟨a, b, γ, SimplyConnectedSpace.paths_homotopic _ _, hγ⟩
  · rintro ⟨a, b, γ, _, hγ⟩
    exact ⟨a, b, γ, hγ⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {n : ℕ} {e : E ≃L[ℝ] Euclidean n} {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M}

local notation "MI" => 𝓘(ℝ, E)
local notation "TS" => SmoothManifolds.TangentData.TangentSpace


private theorem add_tendsto_interval {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    Tendsto (fun h : ℝ => t + h) (𝓝[curveParameterSet (sideAt a b t)] 0)
      (𝓝[Icc a b] t) := by
  have hc : Tendsto (fun h : ℝ => t + h) (𝓝 (0 : ℝ)) (𝓝 t) := by
    have h : Continuous (fun x : ℝ => t + x) := continuous_const.add continuous_id
    simpa only [ContinuousAt, add_zero] using h.continuousAt (x := (0 : ℝ))
  have hmem : ∀ᶠ h in 𝓝[curveParameterSet (sideAt a b t)] 0, t + h ∈ Icc a b := by
    classical
    by_cases ha : t = a
    · subst t
      simp only [sideAt, curveParameterSet]
      filter_upwards [self_mem_nhdsWithin, hc.mono_left nhdsWithin_le_nhds
        (Iio_mem_nhds hab)] with h hh hu
      exact ⟨le_add_of_nonneg_right hh, hu.le⟩
    · by_cases hb : t = b
      · subst t
        simp only [sideAt, ite_eq_right ha, curveParameterSet]
        filter_upwards [self_mem_nhdsWithin, hc.mono_left nhdsWithin_le_nhds
          (Ioi_mem_nhds hab)] with h hh hl
        exact ⟨hl.le, add_le_of_nonpos_right hh⟩
      · exact hc.mono_left nhdsWithin_le_nhds
          (Icc_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm ha)) (lt_of_le_of_ne ht.2 hb))
  exact tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds, hmem⟩

private theorem smoothPiece_of_genome (hS : Matches e S) {γ : ℝ → M} {a b : ℝ}
    (hab : a < b) (hs : SmoothOnInterval S γ a b) :
    SmoothPathPiece MI γ a b := by
  intro t ht
  let c := chartAt E (γ t)
  have hpc : γ t ∈ (chart e c).source := mem_chart_source E _
  have hcc : chart e c ∈ S.smoothStructure.val :=
    hS.symm ▸ mem_image_of_mem _ (IsManifold.chart_mem_maximalAtlas _)
  obtain ⟨U, hU, h0, F, hF, heq⟩ := (hs.2.2 t ht hab).2.2 _ hcc hpc
  let shift := fun x : ℝ => x - t
  have hshift : ContDiff ℝ ∞ shift := contDiff_id.sub contDiff_const
  have hside : Tendsto shift (𝓝[Icc a b] t) (𝓝[curveParameterSet (sideAt a b t)] 0) := by
    have hd := hshift.continuous.continuousWithinAt (s := Icc a b) (x := t)
    rw [ContinuousWithinAt, show shift t = 0 from sub_self t] at hd
    exact tendsto_nhdsWithin_iff.mpr ⟨hd, mem_of_superset self_mem_nhdsWithin (fun x hx => sub_mapsTo_side ht hx)⟩
  refine ⟨fun x => e.symm (F (shift x)), ?_, ?_⟩
  · have hF' := hF.contDiffAt (hU.mem_nhds h0)
    have hFc : ContDiffAt ℝ ∞ F (shift t) := by simpa [shift] using hF'
    exact (e.symm.contDiff.contDiffAt.comp _ hFc).comp t hshift.contDiffAt
  · filter_upwards [heq.comp_tendsto hside] with x hx
    change e (c (γ (t + shift x))) = F (shift x) at hx
    change e.symm (F (shift x)) = c (γ x)
    rw [← hx, e.symm_apply_apply, show t + shift x = x by dsimp [shift]; ring]


private theorem chart_germ {a b : ℝ} {γ : ℝ → M} {t : ℝ}
    (ht : t ∈ Icc a b) (hc : ContinuousOn γ (Icc a b))
    (hs : SmoothPathPiece MI γ a b)
    (d : OpenPartialHomeomorph M E) (hd : d ∈ IsManifold.maximalAtlas MI ∞ M)
    (hp : γ t ∈ d.source) :
    ∃ F : ℝ → E, ContDiffAt ℝ ∞ F t ∧ F =ᶠ[𝓝[Icc a b] t] d ∘ γ := by
  let c := chartAt E (γ t)
  have hpc : γ t ∈ c.source := mem_chart_source E _
  have hcc : c ∈ IsManifold.maximalAtlas MI ∞ M := IsManifold.chart_mem_maximalAtlas _
  have htransition : ContDiffOn ℝ ∞ (c.symm.trans d) (c.symm.trans d).source := by
    have hh := IsManifold.compatible_of_mem_maximalAtlas hcc hd
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hh
    exact (by simpa [contDiffPregroupoid, mfld_simps] using hh.1)
  obtain ⟨F, hF, heq⟩ := hs t ht
  have hcoord : F =ᶠ[𝓝[Icc a b] t] fun x => c (γ x) := by
    simpa only [mfld_simps, Function.comp_def, c] using heq
  have hFt : F t = c (γ t) := hcoord.self_of_nhdsWithin ht
  have ht' : F t ∈ (c.symm.trans d).source := by
    rw [hFt, OpenPartialHomeomorph.trans_source]
    exact ⟨c.map_source hpc, by simpa [c.left_inv hpc] using hp⟩
  refine ⟨(c.symm.trans d) ∘ F,
    (htransition.contDiffAt ((c.symm.trans d).open_source.mem_nhds ht')).comp t hF, ?_⟩
  have hsource : ∀ᶠ x in 𝓝[Icc a b] t, γ x ∈ c.source :=
    (hc t ht) (c.open_source.mem_nhds hpc)
  filter_upwards [hcoord, hsource] with x hx hx'
  change d (c.symm (F x)) = d (γ x)
  rw [hx, c.left_inv hx']

private def stretch (a b x : ℝ) : ℝ :=
  a + (b - a) * Real.smoothTransition ((x - a) / (b - a))

private theorem stretch_left {a b x : ℝ} (hab : a < b) (hx : x ≤ a) :
    stretch a b x = a := by
  simp [stretch, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hab.le))]

private theorem stretch_right {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    stretch a b x = b := by
  rw [stretch, Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (sub_pos.mpr hab)).2 (by linarith)), mul_one, add_sub_cancel]

private theorem stretch_mem {a b : ℝ} (hab : a < b) (x : ℝ) : stretch a b x ∈ Icc a b := by
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab.le) (Real.smoothTransition.nonneg _))
  · calc
      _ ≤ a + (b - a) * 1 := add_le_add_right
        (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (sub_nonneg.mpr hab.le)) _
      _ = b := by ring

private theorem stretch_smooth (a b : ℝ) : ContDiff ℝ ∞ (stretch a b) := by
  unfold stretch
  exact contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)))

private theorem stretch_mono {a b : ℝ} (hab : a < b) : Monotone (stretch a b) :=
  fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left
    (Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right h _)
      (sub_nonneg.mpr hab.le))) (sub_nonneg.mpr hab.le)) _

private theorem smooth_parameter {k : ℕ} (d : Fin (k + 1) → ℝ) (hd : StrictMono d) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ Monotone φ ∧
      (∀ x ≤ d 0, φ x = d 0) ∧ (∀ x ≥ d (Fin.last k), φ x = d (Fin.last k)) ∧
      ∀ i : Fin k, EqOn φ (stretch (d i.castSucc) (d i.succ)) (Icc (d i.castSucc) (d i.succ)) := by
  induction k with
  | zero =>
    refine ⟨fun _ => d 0, contDiff_const, monotone_const, fun _ _ => rfl, ?_, ?_⟩
    · intro x hx
      exact congrArg d (Fin.ext rfl)
    · intro i
      exact i.elim0
  | succ k ih =>
    let δ : Fin (k + 1) → ℝ := d ∘ Fin.castSucc
    let mid := δ (Fin.last k)
    let last := d (Fin.last (k + 1))
    have hml : mid < last := hd (Fin.castSucc_lt_succ (i := Fin.last k))
    obtain ⟨ψ, hψ, hm, hl, hr, hpieces⟩ := ih δ (fun x y h => hd (show x.castSucc < y.castSucc from h))
    let φ := fun x => ψ x + stretch mid last x - mid
    refine ⟨φ, (hψ.add (stretch_smooth _ _)).sub contDiff_const,
      fun x y h => sub_le_sub_right (add_le_add (hm h) (stretch_mono hml h)) _, ?_, ?_, ?_⟩
    · intro x hx
      have hx' : x ≤ mid := hx.trans (hd.monotone (Fin.zero_le _))
      simp [φ, hl x hx, stretch_left hml hx', δ]
    · intro x hx
      have hx' : mid ≤ x := hml.le.trans hx
      rw [show φ x = ψ x + stretch mid last x - mid from rfl, hr x hx', stretch_right hml hx]
      change mid + last - mid = last
      ring
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro x hx
        have hh : mid ≤ x := hx.1
        change ψ x + stretch mid last x - mid = stretch mid last x
        rw [hr x hh]
        change mid + stretch mid last x - mid = stretch mid last x
        ring
      · intro x hx
        have hj : x ≤ mid := hx.2.trans (hd.monotone
          (by rw [Fin.succ_castSucc]; exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _)))
        change ψ x + stretch mid last x - mid = _
        rw [stretch_left hml hj, add_sub_cancel_right]
        exact hpieces j (by simpa only [δ, Function.comp_apply, Fin.succ_castSucc] using hx)

private def genomeSubdivision {a b : ℝ} (d : PathSubdivision a b) : Subdivision a b where
  count := d.count
  point i := if h : i ≤ d.count then d.node ⟨i, Nat.lt_succ_of_le h⟩ else b
  first := by simpa using d.first
  last := by
    rw [dite_eq_left le_rfl]
    exact d.last
  increasing := by
    intro i hi j hj hij
    simp only [dite_eq_left hi.2, dite_eq_left hj.2]
    exact d.strictMono_node hij

private theorem point_node {a b : ℝ} (d : PathSubdivision a b) (i : Fin (d.count + 1)) :
    (genomeSubdivision d).point i = d.node i := by
  simp [genomeSubdivision, Nat.le_of_lt_succ i.isLt]

private theorem piece_subset {a b : ℝ} (d : PathSubdivision a b) (i : Fin d.count) :
    Icc (d.node i.castSucc) (d.node i.succ) ⊆ Icc a b :=
  Icc_subset_Icc (d.first.symm.le.trans (d.strictMono_node.monotone (Fin.zero_le _)))
    ((d.strictMono_node.monotone (Fin.le_last _)).trans d.last.le)

private theorem smooth_on_reparam_piece (hS : Matches e S) {γ κ : ℝ → M} {a b : ℝ}
    (hab : a < b) (hc : ContinuousOn γ (Icc a b)) (hs : SmoothPathPiece MI γ a b)
    (heq : EqOn κ (γ ∘ stretch a b) (Icc a b)) :
    SmoothOnInterval S κ a b := by
  let ρ := stretch a b
  let α := γ ∘ ρ
  have hρ := stretch_smooth a b
  have hmaps : MapsTo ρ univ (Icc a b) := fun x _ => stretch_mem hab x
  have hα : Continuous α := continuousOn_univ.mp (hc.comp hρ.continuous.continuousOn hmaps)
  have hκ : ContinuousOn κ (Icc a b) := hα.continuousOn.congr heq
  refine ⟨hab.le, hκ, fun t ht _ => ⟨by simp, ?_, ?_⟩⟩
  · have hkt := hκ t ht
    rw [ContinuousWithinAt] at hkt ⊢
    simpa only [Function.comp_def, add_zero] using hkt.comp (add_tendsto_interval hab ht)
  · intro d hd hpd
    have hd' : d ∈ chart e '' IsManifold.maximalAtlas MI ∞ M := hS ▸ hd
    obtain ⟨d, hdm, rfl⟩ := hd'
    have hpd' : α t ∈ d.source := by rw [← show κ t = α t from heq ht]; exact hpd
    let U := (fun x : ℝ => α (t + x)) ⁻¹' d.source
    have hshift : ContDiff ℝ ∞ (fun x : ℝ => t + x) := contDiff_const.add contDiff_id
    have hU : IsOpen U := d.open_source.preimage (hα.comp hshift.continuous)
    refine ⟨U, hU, by simpa [U] using hpd', fun x => e (d (α (t + x))), ?_, ?_⟩
    · intro x hx
      have hρx : ρ (t + x) ∈ Icc a b := stretch_mem hab _
      obtain ⟨F, hF, hFeq⟩ := chart_germ hρx hc hs d hdm hx
      have hρt : Tendsto ρ (𝓝 (t + x)) (𝓝[Icc a b] (ρ (t + x))) :=
        tendsto_nhdsWithin_iff.mpr ⟨hρ.continuous.continuousAt,
          Eventually.of_forall (stretch_mem hab)⟩
      have hdα : ContDiffAt ℝ ∞ (fun z => d (α z)) (t + x) :=
        (hF.comp _ hρ.contDiffAt).congr_of_eventuallyEq (hFeq.comp_tendsto hρt).symm
      exact ((e.contDiff.contDiffAt.comp _ hdα).comp x hshift.contDiffAt).contDiffWithinAt
    · have htend := add_tendsto_interval hab ht
      filter_upwards [htend self_mem_nhdsWithin] with x hx
      change e (d (κ (t + x))) = e (d (α (t + x)))
      rw [heq hx]

private theorem toGenomePath (hS : Matches e S) {a b : ℝ} {p q : M}
    (γ : BasedSmoothPathValue MI a b p q) :
    ∃ η : Geo0702.BasedPath S a b p q, Reparametrizes γ η := by
  obtain ⟨d, hd⟩ := γ.val.smoothPieces
  obtain ⟨φ, hφ, hmon, hleft, hright, hpiece⟩ := smooth_parameter d.node d.strictMono_node
  have ha : φ a = a := (congrArg φ d.first.symm).trans ((hleft _ le_rfl).trans d.first)
  have hb : φ b = b := (congrArg φ d.last.symm).trans ((hright _ le_rfl).trans d.last)
  have hmaps : MapsTo φ (Icc a b) (Icc a b) := fun x hx =>
    ⟨ha ▸ hmon hx.1, hb ▸ hmon hx.2⟩
  let κ := fun t : Icc a b => γ.val.curve (φ t)
  let κ' := IccExtend γ.val.ordered κ
  have hk : EqOn κ' (γ.val.curve ∘ φ) (Icc a b) :=
    fun x hx => IccExtend_val γ.val.ordered κ ⟨x, hx⟩
  have hc : ContinuousOn κ' (Icc a b) :=
    (γ.val.continuousOn.comp hφ.continuous.continuousOn hmaps).congr hk
  let η : Geo0702.PiecewiseSmoothPath S a b :=
    ⟨γ.val.ordered, κ, ⟨γ.val.ordered, hc, genomeSubdivision d, by
      intro i hi
      let j : Fin d.count := ⟨i, hi⟩
      change SmoothOnInterval S κ' ((genomeSubdivision d).point j.castSucc)
        ((genomeSubdivision d).point j.succ)
      rw [point_node, point_node]
      apply smooth_on_reparam_piece hS (d.strictMono_node (Fin.castSucc_lt_succ (i := j)))
        (γ.val.continuousOn.mono (piece_subset d j)) (hd j)
      intro x hx
      exact (hk (piece_subset d j hx)).trans (congrArg γ.val.curve (hpiece j hx))⟩⟩
  refine ⟨⟨η, ?_, ?_⟩, φ, hφ, hmon, ha, hb, fun _ => rfl⟩
  · change γ.val.curve (φ a) = p
    rw [ha, γ.property.1]
  · change γ.val.curve (φ b) = q
    rw [hb, γ.property.2]


private def fromGenomePath (hS : Matches e S) {a b : ℝ} {p q : M}
    (η : Geo0702.BasedPath S a b p q) :
    BasedSmoothPathValue MI a b p q := by
  let δ := η.val.piecewiseSmooth.2.2.choose
  let d : PathSubdivision a b :=
    ⟨δ.count, fun i => δ.point i, fun i j hij =>
      δ.increasing ⟨Nat.zero_le _, Nat.le_of_lt_succ i.isLt⟩
        ⟨Nat.zero_le _, Nat.le_of_lt_succ j.isLt⟩ hij, δ.first, δ.last⟩
  exact ⟨⟨IccExtend η.val.ordered η.val.toFun, η.val.ordered, η.val.piecewiseSmooth.2.1,
    ⟨d, fun i => smoothPiece_of_genome hS
      (SmoothManifolds.PathIntegration.Subdivision.start_lt_end δ i.isLt)
      (η.val.piecewiseSmooth.2.2.choose_spec i i.isLt)⟩⟩,
    (IccExtend_val η.val.ordered η.val.toFun ⟨a, left_mem_Icc.mpr η.val.ordered⟩).trans η.property.1,
    (IccExtend_val η.val.ordered η.val.toFun ⟨b, right_mem_Icc.mpr η.val.ordered⟩).trans η.property.2⟩

private def underlyingC1 (hS : Matches e S) {a b : ℝ} {p q : M}
    (γ : BasedSmoothPathValue MI a b p q) (d : PathSubdivision a b)
    (hd : ∀ i : Fin d.count, SmoothPathPiece MI γ.val.curve (d.node i.castSucc) (d.node i.succ)) :
    PiecewiseC1Curve S a b where
  ordered := γ.val.ordered
  toFun := γ.val.curve
  continuousOn := γ.val.continuousOn
  pieces := d.count
  node := d.node
  monotone_node := d.strictMono_node.monotone
  first_node := d.first
  last_node := d.last
  regular i := by
    intro t ht
    let c := chartAt E (γ.val.curve t)
    have hc : chart e c ∈ S.smoothStructure.val :=
      hS.symm ▸ mem_image_of_mem _ (IsManifold.chart_mem_maximalAtlas _)
    obtain ⟨F, hF, heq⟩ := hd i t ht
    have hcoords : (fun x => e (F x)) =ᶠ[𝓝[Icc (d.node i.castSucc) (d.node i.succ)] t]
        fun x => ((chart e c) (γ.val.curve x)).val := by
      filter_upwards [heq] with x hx
      exact congrArg e hx
    exact ⟨chart e c, hc, mem_chart_source E _, e ∘ F,
      (e.contDiff.contDiffAt.comp t hF).of_le (by simp),
      hcoords.self_of_nhdsWithin ht, hcoords.symm⟩

open Geo0702 (fiberCast)
open private fiberCast_trans fiberEquiv fiberEquiv_apply
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws

omit [TopologicalSpace M] in
private theorem cast_natural {B B' : M → Type*} (L : ∀ p, B p → B' p)
    {p q : M} (h : p = q) (v : B p) :
    fiberCast h (L p v) = L q (fiberCast h v) := by
  cases h
  rfl

omit [IsManifold MI ∞ M] in
private theorem total_endpoint {p q : M} (h : p = q)
    (v : TangentSpace MI p) (w : TangentSpace MI q) :
    (⟨p, v⟩ : TangentBundle MI M) = ⟨q, w⟩ ↔ fiberCast h v = w := by
  subst q
  exact ⟨fun hh => eq_of_heq (Bundle.TotalSpace.mk.inj hh).2, fun hh => by cases hh; rfl⟩

private theorem based_eq_marked (D : Connection (tangentBundle S)) {a b : ℝ} {p q : M}
    (η : Geo0702.BasedPath S a b p q) (x : TS S p) :
    let c := representative η.val
    let s : Icc a b := ⟨a, left_mem_Icc.mpr η.val.ordered⟩
    let t : Icc a b := ⟨b, right_mem_Icc.mpr η.val.ordered⟩
    basedTransportValue D η x =
      fiberCast ((representative_apply η.val t).trans η.property.2)
        (transport D c s t
          (fiberCast (η.property.1.symm.trans (representative_apply η.val s).symm) x)) := by
  simp only [basedTransportValue, transportValue, transportAtValue]
  change fiberCast η.property.2 (fiberCast (representative_apply _ _)
    (transport D _ _ _ (fiberCast (representative_apply _ _).symm
      (fiberCast η.property.1.symm x)))) = _
  simp only [fiberCast_trans]

private theorem marked_reparam (D : Connection (tangentBundle S)) {a b : ℝ} {p q : M}
    (c : PiecewiseC1Curve S a b) (ha : c a = p) (hb : c b = q)
    (η : Geo0702.BasedPath S a b p q) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hm : Monotone φ) (hua : φ a = a) (hub : φ b = b)
    (heq : ∀ t : Icc a b, c (φ t) = η.val t) (x : TS S p) :
    basedTransportValue D η x = fiberCast hb
      (transport D c ⟨a, left_mem_Icc.mpr c.ordered⟩ ⟨b, right_mem_Icc.mpr c.ordered⟩
        (fiberCast ha.symm x)) := by
  let r := representative η.val
  let s : Icc a b := ⟨a, left_mem_Icc.mpr c.ordered⟩
  let t : Icc a b := ⟨b, right_mem_Icc.mpr c.ordered⟩
  have hmaps : MapsTo φ (Icc a b) (Icc a b) := fun z hz =>
    ⟨hua ▸ hm hz.1, hub ▸ hm hz.2⟩
  have hr : EqOn (c ∘ φ) r (Icc a b) := fun z hz =>
    (heq ⟨z, hz⟩).trans (representative_apply η.val ⟨z, hz⟩).symm
  have hpw : Specs.Geo0702.Core.TransportLaws.PiecewiseDifferentiable φ a b :=
    ⟨hφ.continuous.continuousOn, 1, fun _ => a, fun _ => b, fun _ => subset_rfl,
      fun _ hz => ⟨0, hz⟩, fun _ => (hφ.differentiable (by simp)).differentiableOn⟩
  let s' : Icc a b := ⟨φ s, hmaps s.property⟩
  let t' : Icc a b := ⟨φ t, hmaps t.property⟩
  have hss : s' = s := Subtype.ext hua
  have htt : t' = t := Subtype.ext hub
  let x' : TS S (c s') := fiberCast ((congrArg (fun z : Icc a b => c z) hss).trans ha).symm x
  have hh := Geo0702.transport_reparam D c r φ subset_rfl hmaps hr hpw
    (Or.inl (hm.monotoneOn _)) s t x'
  change transport D r s t (fiberCast (hr s.property) x') =
    fiberCast (hr t.property) (transport D c s' t' x') at hh
  have hsrc : fiberCast (hr s.property) x' =
      fiberCast (η.property.1.symm.trans (representative_apply η.val s).symm) x := by
    simp only [x', fiberCast_trans]
  rw [hsrc] at hh
  rw [based_eq_marked]
  change fiberCast ((representative_apply η.val t).trans η.property.2)
    (transport D r s t (fiberCast (η.property.1.symm.trans (representative_apply η.val s).symm) x)) = _
  rw [hh, fiberCast_trans]
  have transport_cast (u v : Icc a b) (hu : u = s) (hv : v = t) :
      fiberCast ((congrArg (fun z : Icc a b => c z) hv).trans hb)
        (transport D c u v
          (fiberCast ((congrArg (fun z : Icc a b => c z) hu).trans ha).symm x)) =
      fiberCast hb (transport D c s t (fiberCast ha.symm x)) := by
    subst u v
    rfl
  exact transport_cast s' t' hss htt

private theorem based_linearEquiv (D : Connection (tangentBundle S)) {a b : ℝ} {p q : M}
    (η : Geo0702.BasedPath S a b p q) :
    ∃ A : TS S p ≃ₗ[ℝ] TS S q, ∀ x, A x = basedTransportValue D η x := by
  let s : Icc a b := ⟨a, left_mem_Icc.mpr η.val.ordered⟩
  let t : Icc a b := ⟨b, right_mem_Icc.mpr η.val.ordered⟩
  obtain ⟨A, hA, _⟩ := Geo0702.parallelTransportAt_linearEquiv D η.val s t
  let P : TS S p ≃ₗ[ℝ] TS S (η.val s) := fiberEquiv (E := TS S) η.property.1.symm
  let Q : TS S (η.val t) ≃ₗ[ℝ] TS S q := fiberEquiv (E := TS S) η.property.2
  refine ⟨(P.trans A).trans Q, ?_⟩
  intro x
  simp only [LinearEquiv.trans_apply, P, Q, fiberEquiv_apply, hA]
  rfl

open Specs.GeoEleven.ParallelTransport (PiecewiseParallel)
open Specs.GeoEleven.GeodesicDefs (ParallelAlongOnValue)
open private parallelField_of_equation from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ParallelTransport
open private derivative_iff from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.GenomeCurveDerivative

theorem comparison : comparisonType := by
  intro E M _ _ _ _ _ _ _ _ n e S hS
  have hn : Module.finrank ℝ E = n := e.toLinearEquiv.finrank_eq.trans (by simp [Euclidean])
  subst n
  obtain ⟨L, F, D, m, hL, hF, hD, hm, hLC⟩ :=
    GeoEleven.LeviCivitaBasic.canonicalComparison e S hS
  have hTransport (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
      (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)) (hC : IsLeviCivitaConnectionValue g C)
      {a b : ℝ} {p q : M} (γ : BasedSmoothPathValue 𝓘(ℝ, E) a b p q)
      (η : Geo0702.BasedPath S a b p q) (hrep : Reparametrizes γ η)
      (v : TangentSpace 𝓘(ℝ, E) p) (w : TangentSpace 𝓘(ℝ, E) q) :
      IsParallelTransportValue C γ v w ↔
        basedTransportValue (leviCivitaConnectionValue (m g)) η (L p v) = L q w := by
    obtain ⟨φ, hφ, hmono, ha, hb, heq⟩ := hrep
    have hDC := (hLC g C).mp hC
    have hparallel (c : PiecewiseC1Curve S a b) (V : ∀ t : ℝ, TangentSpace 𝓘(ℝ, E) (c t)) :
        PiecewiseParallel C c V ↔ ParallelField (D C) c (fun t => L (c t) (V t)) := by
      have hd (i : Fin c.pieces) (hi : c.node i.castSucc < c.node i.succ)
          (t : ℝ) (ht : t ∈ Icc (c.node i.castSucc) (c.node i.succ)) :=
        derivative_iff L F hF hS hL C (D C) (hD C)
          (γ := c) (V := V) ht (uniqueDiffOn_Icc hi t ht) 0
      constructor
      · intro hV
        apply parallelField_of_equation
        intro i hi t ht
        simpa only [map_zero] using (hd i hi t ht).mp (hV i hi t ht)
      · intro hV i hi t ht
        exact (hd i hi t ht).mpr (by simpa only [map_zero] using hV.2.2 i hi t ht)
    rw [← hDC]
    constructor
    · rintro ⟨d, V, hV, hVa, hVb⟩
      let c := underlyingC1 hS γ d (fun i => (hV i).1)
      let s : Icc a b := ⟨a, left_mem_Icc.mpr c.ordered⟩
      let t : Icc a b := ⟨b, right_mem_Icc.mpr c.ordered⟩
      have hs : L (c s) (V a) = fiberCast γ.property.1.symm (L p v) := by
        rw [cast_natural (fun x z => L x z)]
        exact congrArg (fun z => L (c s) z)
          ((total_endpoint γ.property.1.symm v (V a)).mp hVa.symm).symm
      have ht : fiberCast γ.property.2 (L (c t) (V b)) = L q w := by
        exact (cast_natural
          (B := fun x => TangentSpace 𝓘(ℝ, E) x) (B' := TS S)
          (fun x z => L x z) γ.property.2 (V b)).trans
          (congrArg (fun z => L q z) ((total_endpoint γ.property.2 (V b) w).mp hVb))
      have hW := (hparallel c V).mp (fun i _ => (hV i).2)
      rw [marked_reparam (D C) c γ.property.1 γ.property.2 η φ hφ hmono ha hb heq, ← hs]
      have hh := Geo0701.C0104.parallel_exists_unique (D C) c s (L (c s) (V a))
      obtain ⟨W, _, _, hu⟩ := hh
      have hsel := Geo0701.C0104.selectedField_parallel (D C) c s (L (c s) (V a))
      have hval := (hu _ hsel.1 hsel.2 t t.property).trans (hu _ hW rfl t t.property).symm
      exact (congrArg (fiberCast γ.property.2) hval).trans ht
    · intro h
      obtain ⟨d, hd⟩ := γ.val.smoothPieces
      let c := underlyingC1 hS γ d hd
      let s : Icc a b := ⟨a, left_mem_Icc.mpr c.ordered⟩
      let t : Icc a b := ⟨b, right_mem_Icc.mpr c.ordered⟩
      let x := fiberCast γ.property.1.symm (L p v)
      let W := selectedField (D C) c s x
      let V : ∀ r : ℝ, TangentSpace 𝓘(ℝ, E) (γ.val.curve r) := fun r => (L (c r)).symm (W r)
      have hW := Geo0701.C0104.selectedField_parallel (D C) c s x
      have hV : PiecewiseParallel C c V := (hparallel c V).mpr
        (by simpa only [V, LinearEquiv.apply_symm_apply] using hW.1)
      refine ⟨d, V, fun i => ⟨hd i, hV i (d.strictMono_node Fin.castSucc_lt_succ)⟩, ?_, ?_⟩
      · apply ((total_endpoint γ.property.1.symm v (V a)).mpr ?_).symm
        apply (L (c s)).injective
        rw [← cast_natural (fun x z => L x z)]
        change x = L (c a) ((L (c a)).symm (W a))
        rw [LinearEquiv.apply_symm_apply]
        exact hW.2.symm
      · apply (total_endpoint γ.property.2 (V b) w).mpr
        apply (L q).injective
        rw [← cast_natural (fun x z => L x z)]
        rw [marked_reparam (D C) c γ.property.1 γ.property.2 η φ hφ hmono ha hb heq] at h
        change fiberCast γ.property.2 (L (c b) ((L (c b)).symm (W b))) = L q w
        rw [LinearEquiv.apply_symm_apply]
        exact h
  refine ⟨L, m, hL, hm, toGenomePath hS, ?_, hTransport, ?_⟩
  · intro a b p q η
    exact ⟨fromGenomePath hS η, fun t => IccExtend_val η.val.ordered η.val.toFun t⟩
  · intro g C hC p
    let Dg := leviCivitaConnectionValue (m g)
    have hHol (A : TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p) :
        A ∈ fullHolonomyValue g C hC p ↔
          ∃ (a b : ℝ) (η : Geo0702.BasedLoop S a b p), ∀ v,
            basedTransportValue Dg η (L p v) = L p (A v) := by
      constructor
      · rintro ⟨a, b, γ, hγ⟩
        obtain ⟨η, hη⟩ := toGenomePath hS γ
        exact ⟨a, b, η, fun v => (hTransport g C hC γ η hη v (A v)).mp (hγ v)⟩
      · rintro ⟨a, b, η, hη⟩
        let γ := fromGenomePath hS η
        have hr : Reparametrizes γ η :=
          ⟨id, contDiff_id, monotone_id, rfl, rfl, fun t =>
            IccExtend_val η.val.ordered η.val.toFun t⟩
        exact ⟨a, b, γ, fun v => (hTransport g C hC γ η hr v (A v)).mpr (hη v)⟩
    refine ⟨hHol, fun W => ?_⟩
    have image_eq {a b : ℝ} (η : Geo0702.BasedLoop S a b p)
        (A : TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p)
        (hA : ∀ v, basedTransportValue Dg η (L p v) = L p (A v)) :
        basedTransportValue Dg η '' (W.map (L p).toLinearMap : Set (TS S p)) =
          (L p) '' (W.map A.toLinearMap : Set (TangentSpace 𝓘(ℝ, E) p)) := by
      simp only [Submodule.map_coe, LinearEquiv.coe_coe, image_image]
      exact congrArg (fun f => f '' (W : Set (TangentSpace 𝓘(ℝ, E) p))) (funext hA)
    constructor
    · intro h a b η
      obtain ⟨B, hB⟩ := based_linearEquiv Dg η
      let A := ((L p).trans B).trans (L p).symm
      have hA (v : TangentSpace 𝓘(ℝ, E) p) :
          basedTransportValue Dg η (L p v) = L p (A v) := by
        simp [A, hB]
      exact (image_eq η A hA).trans (by
        rw [h A ((hHol A).mpr ⟨a, b, η, hA⟩)]
        rfl)
    · intro h A hA
      obtain ⟨a, b, η, hη⟩ := (hHol A).mp hA
      apply SetLike.coe_injective
      apply (Set.image_injective.mpr (L p).injective)
      exact (image_eq η A hη).symm.trans (h a b η)

end

end GeoEleven.HolonomyTransportBridge
