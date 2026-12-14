import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ShortPolygons
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PolygonTurning
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GeodesicIVP
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CompleteExponentialMinimizers

import MathGenome.Internal.RiemannianGeometry01.Geo0701.LoopLength
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ShortLoopHomotopy
set_option autoImplicit false

namespace Geo0701.ShortPolygons

open Geo0701.ShortPolygons.Specs
open _root_.Specs.Geo0701.ShortLoopHomotopy
open Geo0701.FreeLoops.Specs (Loop freelyHomotopic)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData
open P202.MetricData P202.ConnectionData P202.CurveData P202.GeodesicData
  P202.CompleteExponentialData
open Set unitInterval Filter
open scoped ENNReal Topology

universe u v

private theorem node_strict {k : ℕ} : StrictMono (node (k := k)) := by
  intro i j hij
  exact div_lt_div_of_pos_right (by exact_mod_cast hij)
    (by exact_mod_cast Nat.succ_pos k)

@[simp] private theorem node_zero (k : ℕ) : node (0 : Fin (k + 2)) = 0 := by
  simp [node]

@[simp] private theorem node_last (k : ℕ) : node (Fin.last (k + 1)) = 1 := by
  have h : (k : ℝ) + 1 ≠ 0 := by positivity
  simp [node, h]

private noncomputable def nodeI {k : ℕ} (i : Fin (k + 2)) : I :=
  ⟨node i, by
    constructor
    · simpa only [node_zero] using node_strict.monotone (Fin.zero_le i)
    · simpa only [node_last] using node_strict.monotone (Fin.le_last i)⟩

@[simp] private theorem nodeI_zero (k : ℕ) : nodeI (0 : Fin (k + 2)) = 0 :=
  Subtype.ext (node_zero k)

@[simp] private theorem nodeI_last (k : ℕ) : nodeI (Fin.last (k + 1)) = 1 :=
  Subtype.ext (node_last k)

private def cell {k : ℕ} (i : Fin (k + 1)) : Set ℝ :=
  Icc (node i.castSucc) (node i.succ)

private theorem cell_cover {k : ℕ} (t : I) : ∃ i : Fin (k + 1), (t : ℝ) ∈ cell i := by
  have h := P202.PolygonTurning.Icc_eq_iUnion_adjacent
    (node (k := k)) node_strict.monotone
  rw [node_zero, node_last] at h
  exact mem_iUnion.mp (h ▸ t.property)

private theorem edgeTime_raw {k : ℕ} (i : Fin (k + 1)) {t : ℝ} (ht : t ∈ cell i) :
    (edgeTime i t : ℝ) = ((k + 1 : ℕ) : ℝ) * t - i.val := by
  have hp : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hlo := (div_le_iff₀ hp).mp ht.1
  have hhi := (le_div_iff₀ hp).mp ht.2
  simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at hlo
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at hhi
  change ((projIcc 0 1 zero_le_one _ : I) : ℝ) = _
  rw [projIcc_of_mem]
  push_cast
  constructor <;> linarith

@[simp] private theorem edgeTime_left {k : ℕ} (i : Fin (k + 1)) :
    edgeTime i (node i.castSucc) = 0 := by
  apply Subtype.ext
  rw [edgeTime_raw i ⟨le_rfl, node_strict.monotone (Fin.castSucc_le_succ i)⟩]
  change ((k + 1 : ℕ) : ℝ) * ((i.val : ℝ) / (k + 1 : ℕ)) - i.val = 0
  have hp : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

@[simp] private theorem edgeTime_right {k : ℕ} (i : Fin (k + 1)) :
    edgeTime i (node i.succ) = 1 := by
  apply Subtype.ext
  rw [edgeTime_raw i ⟨node_strict.monotone (Fin.castSucc_le_succ i), le_rfl⟩]
  change ((k + 1 : ℕ) : ℝ) * (((i.val + 1 : ℕ) : ℝ) / (k + 1 : ℕ)) - i.val = 1
  have hp : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private theorem continuous_edgeTime {k : ℕ} (i : Fin (k + 1)) :
    Continuous (edgeTime i) :=
  continuous_projIcc.comp (by fun_prop)

/-- Paste finitely many closed time intervals, retaining continuous
dependence on the auxiliary parameter. -/
private theorem glue {P : Type v} {X : Type u} [TopologicalSpace P] [TopologicalSpace X]
    {k : ℕ} (e : Fin (k + 1) → C(P × I, X)) (p : P → Fin (k + 2) → X)
    (hl : ∀ a i, e i (a, 0) = p a i.castSucc)
    (hr : ∀ a i, e i (a, 1) = p a i.succ) :
    ∃ F : C(P × I, X), ∀ a i (t : I), (t : ℝ) ∈ cell i →
      F (a, t) = e i (a, edgeTime i t) := by
  classical
  have agree (a : P) (i j : Fin (k + 1)) (t : I) (hi : (t : ℝ) ∈ cell i)
      (hj : (t : ℝ) ∈ cell j) :
      e i (a, edgeTime i t) = e j (a, edgeTime j t) := by
    have ordered (i j : Fin (k + 1)) (hij : i < j) (hi : (t : ℝ) ∈ cell i)
        (hj : (t : ℝ) ∈ cell j) :
        e i (a, edgeTime i t) = e j (a, edgeTime j t) := by
      have hnode : i.succ ≤ j.castSucc := by
        change i.val + 1 ≤ j.val
        exact hij
      have heq := le_antisymm (node_strict.monotone hnode) (hj.1.trans hi.2)
      have he : i.succ = j.castSucc := node_strict.injective heq
      have ht : (t : ℝ) = node i.succ := le_antisymm hi.2 (heq.le.trans hj.1)
      rw [ht, edgeTime_right, he, edgeTime_left, hr, hl, he]
    rcases lt_trichotomy i j with h | rfl | h
    · exact ordered i j h hi hj
    · rfl
    · exact (ordered j i h hj hi).symm
  let f : P × I → X := fun z =>
    e (cell_cover (k := k) z.2).choose (z.1, edgeTime (cell_cover (k := k) z.2).choose z.2)
  have hf (a : P) (i : Fin (k + 1)) (t : I) (ht : (t : ℝ) ∈ cell i) :
      f (a, t) = e i (a, edgeTime i t) :=
    agree a _ i t (cell_cover t).choose_spec ht
  let A : Fin (k + 1) → Set (P × I) := fun i => {z | (z.2 : ℝ) ∈ cell i}
  have hc : Continuous f := by
    apply (locallyFinite_of_finite A).continuous
    · ext z
      exact ⟨fun _ => mem_univ _, fun _ => mem_iUnion.mpr (cell_cover (k := k) z.2)⟩
    · intro i
      exact isClosed_Icc.preimage (continuous_subtype_val.comp continuous_snd)
    · intro i
      apply ((e i).continuous.comp (continuous_fst.prodMk
        ((continuous_edgeTime i).comp (continuous_subtype_val.comp continuous_snd)))).continuousOn.congr
      rintro ⟨a,t⟩ ht
      exact hf a i t ht
  exact ⟨⟨f, hc⟩, hf⟩

open _root_.D13Unified (OpenTimeInterval)
open P202.CurveConnectionData P202.LeviCivitaData
open SmoothManifolds.MaximalFlowData

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem smooth_position (C : Connection (tangentBundle S)) (J : OpenTimeInterval) (q : ℝ → Phase S)
    (h0 : 0 ∈ J.carrier) (hq : IsGeodesicOn S C J.carrier q) {t : ℝ} (ht : t ∈ J.carrier)
    (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val) (hp : (q t).1 ∈ d.source) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (d (q s).1).val) t := by
  obtain ⟨G, _, hbridge⟩ := P202.Geometry.GeodesicIVP.spray_exists S C
  choose L r hr using P202.Geometry.GeodesicIVP.maximal_exists_from_spray C G hbridge
  let F : CurveFamily (Phase S) := ⟨L, r⟩
  let w := q 0
  have hmax : IsMaximalFamily S C F := hr
  obtain ⟨hJ, hagree⟩ := (hr w).2.2.2 J q h0 rfl hq
  have hdomain : (t, w) ∈ flowDomain F := hJ ht
  have hsm := ((P202.Geometry.GeodesicIVP.domain_open_smooth S C F hmax).2 _ hdomain).2
  obtain ⟨e, he, hw⟩ := (phaseManifold S).smoothStructure.property.1.1 w
  have hpd : (F.curve w t).1 ∈ d.source := by
    change (r w t).1 ∈ d.source
    rwa [hagree ht]
  obtain ⟨U, hU, htU, H, hH, hrep⟩ := hsm.2 e he d hd hw hpd
  let φ : ℝ → ℝ × Euclidean (n + n) := fun s => (s, (e w).val)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := by fun_prop
  apply ((hH.contDiffAt (hU.mem_nhds htU)).comp t hφ.contDiffAt).congr_of_eventuallyEq
  have hφ' : Tendsto (fun s : ℝ => (s, w)) (𝓝 t) (𝓝 (t, w)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  filter_upwards [hrep.comp_tendsto hφ', J.isOpen.mem_nhds ht] with s hs hsJ
  exact (congrArg (fun z : Phase S => (d z.1).val) (hagree hsJ).symm).trans hs.symm

private theorem smoothPiece_coordinateC1 {f : ℝ → M} {J : Set ℝ}
    (h : SmoothPiece S f J) : CoordinateC1On S f J := by
  intro t ht
  obtain ⟨d, hd, hsrc, x, hs, h0, he⟩ := h t ht
  exact ⟨d, hd, hsrc, x, hs.of_le (by simp), h0, he⟩

private theorem smooth_piece_congr {f h : ℝ → M} {J : Set ℝ}
    (hsm : SmoothPiece S f J) (heq : EqOn h f J) : SmoothPiece S h J := by
  intro t ht
  obtain ⟨d, hd, hsrc, x, hxd, hx0, hxe⟩ := hsm t ht
  refine ⟨d, hd, ?_, x, hxd, ?_, ?_⟩
  · rwa [heq ht]
  · rwa [heq ht]
  · filter_upwards [eventually_mem_nhdsWithin, hxe] with s hs hx
    rw [heq hs, hx]

private def affineTime {k : ℕ} (i : Fin (k + 1)) (t : ℝ) : ℝ :=
  ((k + 1 : ℕ) : ℝ) * t - i.val

private theorem affineTime_mem {k : ℕ} (i : Fin (k + 1)) {t : ℝ} (ht : t ∈ cell i) :
    affineTime i t ∈ Icc 0 1 := by
  rw [show affineTime i t = (edgeTime i t : ℝ) from (edgeTime_raw i ht).symm]
  exact (edgeTime i t).property

private theorem cell_subset {k : ℕ} (i : Fin (k + 1)) : cell i ⊆ Icc 0 1 :=
  fun _ ht => ⟨(nodeI i.castSucc).2.1.trans ht.1, ht.2.trans (nodeI i.succ).2.2⟩

private theorem width {k : ℕ} (i : Fin (k + 1)) :
    (node i.succ - node i.castSucc) * ((k + 1 : ℕ) : ℝ) = 1 := by
  rw [node, node, ← sub_div]
  have hp : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hp]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

private theorem edge_curve [PreconnectedSpace M] (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) {δ : ℝ}
    (connector : C(ClosePairs g δ × I, M)) (hc : IsShortConnector g C δ connector)
    {k : ℕ} (i : Fin (k + 1)) (z : ClosePairs g δ) :
    ∃ c : PiecewiseC1Curve S (node i.castSucc) (node i.succ),
      SmoothPiece S c (cell i) ∧
      (∀ t ∈ cell i, c t = connector (z, edgeTime i t)) ∧
      length g c = lengthDistance g z.val.1 z.val.2 := by
  obtain ⟨γ, J, q, _, hJ, hq, htrace⟩ := hc.realizes z
  let f : ℝ → M := fun t => (q (affineTime i t)).1
  have htrace' (t : ℝ) (ht : t ∈ cell i) : f t = connector (z, edgeTime i t) := by
    have h := htrace (edgeTime i t)
    rw [edgeTime_raw i ht] at h
    exact (h.1.trans h.2.1).symm
  have hsm : SmoothPiece S f (cell i) := by
    intro t ht
    obtain ⟨d, hd, hp⟩ := S.smoothStructure.property.1.1 (f t)
    have h := smooth_position C J q (hJ ⟨le_rfl, zero_le_one⟩) hq
      (hJ (affineTime_mem i ht)) d hd hp
    have ha : ContDiff ℝ (⊤ : ℕ∞) (affineTime i) := by unfold affineTime; fun_prop
    exact ⟨d, hd, hp, fun s => (d (f s)).val, h.comp t ha.contDiffAt, rfl, EventuallyEq.rfl⟩
  have hcont : ContinuousOn f (cell i) :=
    ((connector.continuous.comp
      (continuous_const.prodMk (continuous_edgeTime i))).continuousOn).congr htrace'
  let c : PiecewiseC1Curve S (node i.castSucc) (node i.succ) :=
    { ordered := node_strict.monotone (Fin.castSucc_le_succ i)
      toFun := f
      continuousOn := hcont
      pieces := 1
      node := fun j => if j = 0 then node i.castSucc else node i.succ
      monotone_node := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · exact le_rfl
        · exact node_strict.monotone (Fin.castSucc_le_succ i)
        · exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hab |>.elim
        · exact le_rfl
      first_node := by simp
      last_node := ite_eq_right (by decide)
      regular := by intro j; fin_cases j; exact smoothPiece_coordinateC1 hsm }
  refine ⟨c, hsm, htrace', ?_⟩
  let a : ℝ := (k + 1 : ℕ)
  have ha : 0 < a := by dsimp [a]; positivity
  let r := affineCurve S q a (-(i.val : ℝ))
  have hr := P202.Geometry.GeodesicIVP.geodesic_affine C a (-(i.val : ℝ)) hq
  have hspeed (t : ℝ) (ht : t ∈ cell i) :
      speed g c t = a * lengthDistance g z.val.1 z.val.2 := by
    have ht' : t ∈ affineDomain J.carrier a (-(i.val : ℝ)) := by
      change a * t + -(i.val : ℝ) ∈ J.carrier
      rw [← sub_eq_add_neg]
      exact hJ (affineTime_mem i ht)
    have hf : (fun s => (r s).1) = c.toFun := by
      funext s
      change (q (a * s + -(i.val : ℝ))).1 = (q (a * s - i.val)).1
      rw [sub_eq_add_neg]
    have hs : speed g (fun s => (r s).1) t = a * lengthDistance g z.val.1 z.val.2 := by
      have hv : HasVelocityAt S (fun s => (r s).1) t (r t).2 := by
        simpa only [HasVelocityWithinAt, HasVelocityAt, continuousWithinAt_univ,
          hasDerivWithinAt_univ] using (hr t ht').1
      rw [speed, P202.Geometry.PiecewiseCurves.velocity_eq hv]
      change tangentNorm g (q (a * t + -(i.val : ℝ))).1
        (a • (q (a * t + -(i.val : ℝ))).2) = _
      rw [P202.Geometry.SmoothMetrics.tangentNorm_smul, abs_of_pos ha, ← sub_eq_add_neg]
      have h := (htrace (edgeTime i t)).2.2
      rw [edgeTime_raw i ht] at h
      exact congrArg (a * ·) h
    rwa [hf] at hs
  unfold length
  rw [intervalIntegral.integral_congr (fun t ht => hspeed t (by
    simpa only [cell, uIcc_of_le c.ordered] using ht))]
  rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc, width i, one_mul]


@[simp] private theorem cyclicIndex_castSucc {k : ℕ} (i : Fin (k + 1)) :
    cyclicIndex i.castSucc = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

@[simp] private theorem cyclicIndex_last (k : ℕ) :
    cyclicIndex (Fin.last (k + 1)) = 0 := by
  apply Fin.ext
  exact Nat.mod_self _

@[simp] private theorem cyclicIndex_zero (k : ℕ) :
    cyclicIndex (0 : Fin (k + 2)) = 0 := by
  apply Fin.ext
  exact Nat.zero_mod _

private theorem polygon_nodes (g : RiemannianMetric S) {δ : ℝ} (hδ : 0 < δ)
    (connector : C(ClosePairs g δ × I, M)) {C : Connection (tangentBundle S)}
    (hc : IsShortConnector g C δ connector) {k : ℕ} (v : ShortTuples g δ k)
    {f : I → M} (hf : IsPolygon g hδ connector v f) (j : Fin (k + 2)) :
    f (nodeI j) = v.val (cyclicIndex j) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have h := hf (Fin.last k) (nodeI (Fin.last (k + 1))) (by
      rw [← Fin.succ_last]
      exact ⟨node_strict.monotone (Fin.castSucc_le_succ _), le_rfl⟩)
    change f _ = connector (edgePair g hδ v (Fin.last k),
      edgeTime (Fin.last k) (node (Fin.last (k + 1)))) at h
    rw [← Fin.succ_last, edgeTime_right, hc.target] at h
    exact h
  · have h := hf i (nodeI i.castSucc)
      ⟨le_rfl, node_strict.monotone (Fin.castSucc_le_succ i)⟩
    change f _ = connector (edgePair g hδ v i, edgeTime i (node i.castSucc)) at h
    rwa [edgeTime_left, hc.source] at h

theorem join_conditional
    (normalize_length : Geo0701.LoopLength.Specs.normalize_lengthType.{u})
    (minimizing_edges : Geo0701.LoopLength.Specs.minimizing_edgesType.{u}) :
    Specs.joinType.{u} := by
  intro n M _ _ S g C δ hδ connector hc k
  let e (i : Fin (k + 1)) : C(ShortTuples g δ k × I, M) :=
    connector.comp ⟨fun z => (edgePair g hδ z.1 i, z.2), by
      apply Continuous.prodMk _ continuous_snd
      apply Continuous.subtype_mk
      exact ((continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)).prodMk
        ((continuous_apply _).comp (continuous_subtype_val.comp continuous_fst))⟩
  obtain ⟨F, hF⟩ := glue e (fun v j => v.val (cyclicIndex j))
    (fun v i => hc.source (edgePair g hδ v i)) (fun v i => hc.target (edgePair g hδ v i))
  refine ⟨F, ?_⟩
  intro v
  have hf : IsPolygon g hδ connector v (fun t => F (v, t)) := hF v
  refine ⟨hf, ?_⟩
  have hn (j : Fin (k + 2)) := polygon_nodes g hδ connector hc v hf j
  let A : C(I, M) := F.comp ⟨fun t => (v, t), continuous_const.prodMk continuous_id⟩
  have hA : A 0 = A 1 := by
    change F (v, 0) = F (v, 1)
    have hl := hn 0
    have hr := hn (Fin.last (k + 1))
    rw [nodeI_zero, cyclicIndex_zero] at hl
    rw [nodeI_last, cyclicIndex_last] at hr
    exact hl.trans hr.symm
  let β := Geo0701.FreeLoops.Specs.normalize zero_lt_one A hA
  have hβ (t : I) : β.2 t = F (v, t) := by
    change A ((iccHomeoI 0 1 zero_lt_one).symm t) = A t
    congr 1
    apply Subtype.ext
    simp
  let f : ℝ → M := A ∘ projIcc 0 1 zero_le_one
  have hval (t : I) : f t = F (v, t) := by
    change A (projIcc 0 1 zero_le_one t) = A t
    rw [projIcc_val]
  have hfn (j : Fin (k + 2)) : f (node j) = v.val (cyclicIndex j) :=
    (hval (nodeI j)).trans (hn j)
  choose d hd hedge hdlen using fun i : Fin (k + 1) =>
    edge_curve g C connector hc i (edgePair g hδ v i)
  have heq (i : Fin (k + 1)) : EqOn (d i) f (cell i) := by
    intro t ht
    let s : I := ⟨t, cell_subset i ht⟩
    change d i t = f (s : ℝ)
    exact (hedge i t ht).trans ((hval s).trans (hf i s ht)).symm
  have hsmooth (i : Fin (k + 1)) : SmoothPiece S f (cell i) :=
    smooth_piece_congr (hd i) (heq i).symm
  let c : PiecewiseC1Curve S 0 1 :=
    { ordered := zero_le_one
      toFun := f
      continuousOn := (A.continuous.comp continuous_projIcc).continuousOn
      pieces := k + 1
      node := node
      monotone_node := node_strict.monotone
      first_node := node_zero k
      last_node := node_last k
      regular := fun i => smoothPiece_coordinateC1 (hsmooth i) }
  have hlen (i : Fin (k + 1)) :
      length g (d i) = lengthDistance g (c (node i.castSucc)) (c (node i.succ)) := by
    change length g (d i) = lengthDistance g (f (node i.castSucc)) (f (node i.succ))
    rw [hfn, hfn]
    exact hdlen i
  obtain ⟨hmetric, hintegral⟩ := minimizing_edges g c (k + 1) node
    node_strict.monotone (node_zero k) (node_last k) d heq hlen
  refine ⟨β, c, fun t => ⟨hβ t, hval t⟩, hsmooth, ?_, ?_⟩
  · rw [show Geo0701.FreeLoops.Specs.length g β =
        Geo0701.LoopLength.Specs.arcLength g f (Icc 0 1) from
        normalize_length g zero_lt_one A hA f (fun t => (hval t).symm)]
    exact hmetric.trans (Finset.sum_congr rfl (fun i _ => by
      change ENNReal.ofReal (lengthDistance g (f (node i.castSucc)) (f (node i.succ))) = _
      rw [hfn, hfn]))
  · exact hintegral.trans (Finset.sum_congr rfl (fun i _ => by
      change lengthDistance g (f (node i.castSucc)) (f (node i.succ)) = _
      rw [hfn, hfn]))


private theorem uniform_loop [PreconnectedSpace M] (g : RiemannianMetric S)
    (α : Loop M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s t : I, |(s : ℝ) - t| < ε →
      lengthDistance g (α.2 s) (α.2 t) < δ := by
  obtain ⟨d, he, hd⟩ := P202.Geometry.CompleteExponentialMinimizers.lengthDistance_metric g
  have hcont : @Continuous I M _ d.toUniformSpace.toTopologicalSpace (fun t => α.2 t) := by
    rw [he]
    exact α.2.continuous
  let _ := d
  obtain ⟨ε, hε, hclose⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hcont) δ hδ
  refine ⟨ε, hε, fun s t h => ?_⟩
  rw [← hd]
  exact hclose (by simpa [Subtype.dist_eq, Real.dist_eq] using h)

private noncomputable def localTime {k : ℕ} (i : Fin (k + 1)) : C(I, I) :=
  let f := (iccHomeoI (node i.castSucc) (node i.succ)
    (node_strict (Fin.castSucc_lt_succ (i := i)))).symm
  ⟨fun t => ⟨f t, cell_subset i (f t).property⟩,
    (continuous_subtype_val.comp f.continuous).subtype_mk _⟩

private theorem localTime_mem {k : ℕ} (i : Fin (k + 1)) (s : I) :
    (localTime i s : ℝ) ∈ cell i :=
  ((iccHomeoI (node i.castSucc) (node i.succ)
    (node_strict (Fin.castSucc_lt_succ (i := i)))).symm s).property

@[simp] private theorem localTime_zero {k : ℕ} (i : Fin (k + 1)) :
    localTime i 0 = nodeI i.castSucc := by
  apply Subtype.ext
  change ((iccHomeoI _ _ (node_strict (Fin.castSucc_lt_succ (i := i)))).symm (0 : I) : ℝ) = _
  simp [nodeI]

@[simp] private theorem localTime_one {k : ℕ} (i : Fin (k + 1)) :
    localTime i 1 = nodeI i.succ := by
  apply Subtype.ext
  change ((iccHomeoI _ _ (node_strict (Fin.castSucc_lt_succ (i := i)))).symm (1 : I) : ℝ) = _
  simp [nodeI]

private theorem localTime_edgeTime {k : ℕ} (i : Fin (k + 1)) (t : I)
    (ht : (t : ℝ) ∈ cell i) : localTime i (edgeTime i t) = t := by
  apply Subtype.ext
  change ((iccHomeoI _ _ (node_strict (Fin.castSucc_lt_succ (i := i)))).symm (edgeTime i t) : ℝ) = _
  rw [iccHomeoI_symm_apply_coe, edgeTime_raw i ht]
  have hleft : ((k + 1 : ℕ) : ℝ) * node i.castSucc = i.val := by
    change ((k + 1 : ℕ) : ℝ) * ((i.val : ℝ) / (k + 1 : ℕ)) = i.val
    have hp : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have h := width i
  calc
    _ = ((node i.succ - node i.castSucc) * ((k + 1 : ℕ) : ℝ)) *
        ((t : ℝ) - node i.castSucc) + node i.castSucc := by rw [← hleft]; ring
    _ = t := by rw [h]; ring

private theorem cell_width {k : ℕ} (i : Fin (k + 1)) :
    node i.succ - node i.castSucc = 1 / (k + 1 : ℝ) := by
  rw [eq_div_iff (by positivity)]
  simpa only [Nat.cast_add, Nat.cast_one] using width i

private theorem partition_bound [PreconnectedSpace M] (g : RiemannianMetric S)
    (α : Loop M) (k : ℕ) :
    (∑ i : Fin (k + 1), ENNReal.ofReal
      (lengthDistance g (α.2 (nodeI i.castSucc)) (α.2 (nodeI i.succ)))) ≤
      Geo0701.FreeLoops.Specs.length g α := by
  let j (i : ℕ) : Fin (k + 2) := ⟨min i (k + 1), by omega⟩
  let t (i : ℕ) := nodeI (j i)
  have hm : Monotone t := fun a b hab => node_strict.monotone (min_le_min_right _ hab)
  let p : ℕ × {t : ℕ → I // Monotone t} := ⟨k + 1, t, hm⟩
  have hp := le_iSup (fun p : ℕ × {t : ℕ → I // Monotone t} =>
    ∑ i ∈ Finset.range p.1, ENNReal.ofReal
      (lengthDistance g (α.2 (p.2.val (i + 1))) (α.2 (p.2.val i)))) p
  refine le_trans ?_ hp
  change _ ≤ ∑ i ∈ Finset.range (k + 1), ENNReal.ofReal
    (lengthDistance g (α.2 (t (i + 1))) (α.2 (t i)))
  rw [← Fin.sum_univ_eq_sum_range]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  have h₁ : j i.val = i.castSucc := Fin.ext (min_eq_left (by omega))
  have h₂ : j (i.val + 1) = i.succ := Fin.ext (min_eq_left (by omega))
  dsimp only [t]
  rw [h₁, h₂, P202.Geometry.CompleteExponentialMinimizers.lengthDistance_comm]

theorem replace_conditional
    (normalize_length : Geo0701.LoopLength.Specs.normalize_lengthType.{u})
    (minimizing_edges : Geo0701.LoopLength.Specs.minimizing_edgesType.{u})
    (arc_replacement : _root_.Specs.Geo0701.ShortLoopHomotopy.arc_replacementType.{u}) :
    Specs.replaceType.{u} := by
  intro n M _ _ S g C δ hδ connector hsmall hc α
  obtain ⟨ε, hε, hclose⟩ := uniform_loop g α hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let p (j : Fin (k + 2)) := α.2 (nodeI j)
  let v₀ (i : Fin (k + 1)) := p i.castSucc
  have hv (j : Fin (k + 2)) : v₀ (cyclicIndex j) = p j := by
    refine Fin.lastCases ?_ (fun i => by simp [v₀]) j
    rw [cyclicIndex_last]
    change α.2 (nodeI ((0 : Fin (k + 1)).castSucc)) = α.2 (nodeI (Fin.last (k + 1)))
    rw [Fin.castSucc_zero, nodeI_zero, nodeI_last, α.2.source, α.2.target]
  let a (i : Fin (k + 1)) : C(I, M) := α.2.toContinuousMap.comp (localTime i)
  have hd (i : Fin (k + 1)) (s t : I) : lengthDistance g (a i s) (a i t) ≤ δ := by
    apply (hclose (localTime i s) (localTime i t) _).le
    have hs := localTime_mem i s
    have ht := localTime_mem i t
    rw [abs_lt]
    have hwidth := cell_width i
    change node i.castSucc ≤ (localTime i s : ℝ) ∧ _ at hs
    change node i.castSucc ≤ (localTime i t : ℝ) ∧ _ at ht
    exact ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  have ha0 (i : Fin (k + 1)) : a i 0 = p i.castSucc := by
    change α.2 (localTime i 0) = _
    rw [localTime_zero]
  have ha1 (i : Fin (k + 1)) : a i 1 = p i.succ := by
    change α.2 (localTime i 1) = _
    rw [localTime_one]
  let v : ShortTuples g δ k := ⟨v₀, fun i => by
    rw [hv, hv, ← ha0, ← ha1]
    exact hd i 0 1⟩
  obtain ⟨F, hF⟩ := join_conditional normalize_length minimizing_edges
    g C hδ connector hc k
  obtain ⟨hpoly, β, _, hβ, _, hlen, _⟩ := hF v
  have hpolyβ : IsPolygon g hδ connector v (fun t => β.2 t) := fun i t ht =>
    (hβ t).1.trans (hpoly i t ht)
  have localHomotopy (i : Fin (k + 1)) :
      ∃ H : C(I × I, M),
        (∀ t : I, H (0, t) = a i t) ∧
        (∀ t : I, H (1, t) = connector (edgePair g hδ v i, t)) ∧
        (∀ s : I, H (s, 0) = p i.castSucc ∧ H (s, 1) = p i.succ) := by
    obtain ⟨q, U, hsub, hU⟩ := hsmall (range (a i)) (by
      rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
      exact (hd i s t).trans (by linarith))
    obtain ⟨H, _, H0, H1, Hedge⟩ :=
      arc_replacement g C connector hδ hc (a i) (hd i) hU (fun t => hsub (mem_range_self t))
    refine ⟨H, H0, ?_, fun s => ⟨(Hedge s).1.trans (ha0 i), (Hedge s).2.trans (ha1 i)⟩⟩
    intro t
    rw [H1 t]
    apply congrArg connector
    refine Prod.ext ?_ ?_
    swap
    · rfl
    apply Subtype.ext
    exact Prod.ext ((ha0 i).trans (hv _).symm) ((ha1 i).trans (hv _).symm)
  choose H H0 H1 Hb using localHomotopy
  obtain ⟨K, hK⟩ := glue H (fun _ => p) (fun s i => (Hb i s).1) (fun s i => (Hb i s).2)
  refine ⟨k, v, β, hpolyβ, ⟨K, ?_, ?_, ?_⟩, ?_⟩
  · intro t
    obtain ⟨i, hi⟩ := cell_cover (k := k) t
    rw [hK 0 i t hi, H0 i]
    change α.2 (localTime i (edgeTime i t)) = α.2 t
    rw [localTime_edgeTime i t hi]
  · intro t
    obtain ⟨i, hi⟩ := cell_cover (k := k) t
    rw [hK 1 i t hi, H1 i]
    exact (hpolyβ i t hi).symm
  · intro s
    let l : Fin (k + 1) := 0
    let r : Fin (k + 1) := Fin.last k
    have hl := hK s l (nodeI l.castSucc)
      ⟨le_rfl, node_strict.monotone (Fin.castSucc_le_succ l)⟩
    have hr := hK s r (nodeI r.succ)
      ⟨node_strict.monotone (Fin.castSucc_le_succ r), le_rfl⟩
    change K (s, nodeI l.castSucc) = H l (s, edgeTime l (node l.castSucc)) at hl
    change K (s, nodeI r.succ) = H r (s, edgeTime r (node r.succ)) at hr
    rw [edgeTime_left, (Hb l s).1] at hl
    rw [edgeTime_right, (Hb r s).2] at hr
    have hleft : K (s, 0) = α.1 := by
      simpa only [l, p, Fin.castSucc_zero, nodeI_zero, α.2.source] using hl
    have hright : K (s, 1) = α.1 := by
      simpa only [r, p, Fin.succ_last, nodeI_last, α.2.target] using hr
    exact hleft.trans hright.symm
  · rw [hlen]
    change (∑ i : Fin (k + 1), ENNReal.ofReal (lengthDistance g
      (v₀ (cyclicIndex i.castSucc)) (v₀ (cyclicIndex i.succ)))) ≤ _
    simp_rw [hv]
    exact partition_bound g α k

end Geo0701.ShortPolygons

universe v8_closure_02720c2a8fdce623_u0
theorem _root_.«Geo0701».«ShortPolygons».«join» : _root_.«Geo0701».«ShortPolygons».«Specs».«joinType».{v8_closure_02720c2a8fdce623_u0} :=
  @_root_.«Geo0701».«ShortPolygons».«join_conditional».{v8_closure_02720c2a8fdce623_u0} (@_root_.«Geo0701».«LoopLength».«normalize_length».{v8_closure_02720c2a8fdce623_u0}) (@_root_.«Geo0701».«LoopLength».«minimizing_edges».{v8_closure_02720c2a8fdce623_u0})
theorem _root_.«Geo0701».«ShortPolygons».«replace» : _root_.«Geo0701».«ShortPolygons».«Specs».«replaceType».{v8_closure_02720c2a8fdce623_u0} :=
  @_root_.«Geo0701».«ShortPolygons».«replace_conditional».{v8_closure_02720c2a8fdce623_u0} (@_root_.«Geo0701».«LoopLength».«normalize_length».{v8_closure_02720c2a8fdce623_u0}) (@_root_.«Geo0701».«LoopLength».«minimizing_edges».{v8_closure_02720c2a8fdce623_u0}) (@_root_.«Geo0701».«ShortLoopHomotopy».«arc_replacement».{v8_closure_02720c2a8fdce623_u0})
