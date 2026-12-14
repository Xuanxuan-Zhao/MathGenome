import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.SmoothMinimizingPolygon
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0105
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LoopClassTransport
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LoopLength
import Mathlib.Algebra.Order.ToIntervalMod
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.MetricGeodesicCompleteness

set_option autoImplicit false

namespace Geo0701.SmoothMinimizingPolygon

open SmoothManifolds.AtlasData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CompleteExponentialData P202.CurveData
open Geo0701.ShortPolygons.Specs
open _root_.Specs.Geo0701.ShortLoopHomotopy
open Geo0701.FreeLoops.Specs (Loop freelyHomotopic)
open P202.Geometry.CompleteExponentialMinimizers
open Set unitInterval
open scoped ENNReal BigOperators Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
  {S : SmoothManifold n .euclidean M} {δ : ℝ} {k : ℕ}

private theorem edgeTime_monotone (i : Fin (k + 1)) :
    Monotone (fun t : I => edgeTime i t) := by
  intro a b hab
  apply monotone_projIcc zero_le_one
  gcongr

private theorem edgeTime_zero (i : Fin (k + 1)) : edgeTime i (0 : I) = 0 := by
  apply projIcc_of_le_left
  simp

private theorem edgeTime_one (i : Fin (k + 1)) : edgeTime i (1 : I) = 1 := by
  apply projIcc_of_right_le
  have hi : (i.val : ℝ) + 1 ≤ (k : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)
  simp
  linarith

private theorem arclengthTime_mono (g : RiemannianMetric S) (v : ShortTuples g δ k) :
    Monotone (Specs.arclengthTime g v) := by
  intro s t hst
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (edgeTime_monotone i hst) (lengthDistance_nonneg g _ _)

omit [PreconnectedSpace M] in
private theorem arclengthTime_continuous (g : RiemannianMetric S) (v : ShortTuples g δ k) :
    Continuous (Specs.arclengthTime g v) := by
  unfold Specs.arclengthTime
  refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
  have ha : Continuous (fun t : I => ((k + 1 : ℕ) : ℝ) * (t : ℝ) - i.val) := by
    fun_prop
  exact continuous_subtype_val.comp (continuous_projIcc.comp ha)

omit [PreconnectedSpace M] in
@[simp] private theorem arclengthTime_zero (g : RiemannianMetric S) (v : ShortTuples g δ k) :
    Specs.arclengthTime g v 0 = 0 := by
  unfold Specs.arclengthTime
  apply Finset.sum_eq_zero
  intro i _
  rw [edgeTime_zero]
  exact mul_zero _

omit [PreconnectedSpace M] in
@[simp] private theorem arclengthTime_one (g : RiemannianMetric S) (v : ShortTuples g δ k) :
    Specs.arclengthTime g v 1 = ∑ i, Specs.edgeLength g v i := by
  unfold Specs.arclengthTime
  apply Finset.sum_congr rfl
  intro i _
  rw [edgeTime_one]
  exact mul_one _

/-- Every ordered subarc of a short connector has distance equal to
elapsed time times the full connector's speed. -/
private theorem connector_distance (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (connector : C(ClosePairs g δ × I, M))
    (hc : IsShortConnector g C δ connector) (z : ClosePairs g δ) (s t : I) (hst : s ≤ t) :
    lengthDistance g (connector (z, s)) (connector (z, t)) =
      ((t : ℝ) - s) * lengthDistance g z.val.1 z.val.2 := by
  obtain ⟨γ, J, q, _, hJ, hq, htrace⟩ := hc.realizes z
  let D := lengthDistance g z.val.1 z.val.2
  have hle (a b : I) (hab : a ≤ b) :
      lengthDistance g (connector (z, a)) (connector (z, b)) ≤ ((b : ℝ) - a) * D := by
    obtain ⟨c, hpos, hlen⟩ :=
      P202.Geometry.MetricGeodesicCompleteness.geodesic_segment_length g C hC J q hq
        (a := a) (b := b) hab (hJ a.2) (hJ b.2)
    rw [(htrace a).1, (htrace a).2.1, (htrace b).1, (htrace b).2.1,
      ← hpos a, ← hpos b]
    dsimp only [D]
    rw [← (htrace a).2.2, ← hlen]
    exact lengthDistance_le_length g c
  apply le_antisymm (hle s t hst)
  have hpre := hle 0 s (show (0 : I) ≤ s from bot_le)
  have hpost := hle t 1 (show t ≤ (1 : I) from le_top)
  have htri₁ := lengthDistance_triangle g (connector (z, 0)) (connector (z, s)) (connector (z, 1))
  have htri₂ := lengthDistance_triangle g (connector (z, s)) (connector (z, t)) (connector (z, 1))
  have hend : lengthDistance g (connector (z, 0)) (connector (z, 1)) = D := by
    rw [hc.source, hc.target]
  rw [hend] at htri₁
  change lengthDistance g (connector (z, 0)) (connector (z, s)) ≤ ((s : ℝ) - 0) * D at hpre
  change lengthDistance g (connector (z, t)) (connector (z, 1)) ≤ (1 - (t : ℝ)) * D at hpost
  change ((t : ℝ) - s) * D ≤ _
  linarith [show ((t : ℝ) - s) * D + ((s : ℝ) - 0) * D + (1 - (t : ℝ)) * D = D by ring]

private theorem arcLength_distance_le {A : Type*} [LinearOrder A]
    (g : RiemannianMetric S) (f : A → M) {a b : A} (hab : a ≤ b) :
    ENNReal.ofReal (lengthDistance g (f a) (f b)) ≤ LoopLength.Specs.arcLength g f (Icc a b) := by
  let p (j : ℕ) := if j = 0 then a else b
  have hm : Monotone p := by
    intro i j hij
    by_cases hj : j = 0
    · have hi : i = 0 := by omega
      simp [p, hi, hj]
    · by_cases hi : i = 0 <;> simp [p, hi, hj, hab]
  have hin (j : ℕ) : p j ∈ Icc a b := by
    by_cases hj : j = 0 <;> simp [p, hj, hab]
  unfold LoopLength.Specs.arcLength
  refine le_iSup_of_le ⟨1, p, hm, hin⟩ ?_
  simp [p, lengthDistance_comm]

/-- Bounds on ordered distances by increments telescope over partitions. -/
private theorem arcLength_le_of_increments {A : Type*} [LinearOrder A]
    (g : RiemannianMetric S) (f : A → M) (F : A → ℝ) {a b : A} (hab : a ≤ b)
    (hF : MonotoneOn F (Icc a b))
    (hf : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      lengthDistance g (f x) (f y) ≤ F y - F x) :
    LoopLength.Specs.arcLength g f (Icc a b) ≤ ENNReal.ofReal (F b - F a) := by
  unfold LoopLength.Specs.arcLength
  refine iSup_le fun ⟨m, p, hp, hin⟩ => ?_
  have hinc (i : ℕ) : 0 ≤ F (p (i + 1)) - F (p i) :=
    sub_nonneg.mpr (hF (hin _) (hin _) (hp (Nat.le_succ i)))
  calc
    _ ≤ ∑ i ∈ Finset.range m, ENNReal.ofReal (F (p (i + 1)) - F (p i)) := by
      refine Finset.sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal ?_
      rw [lengthDistance_comm]
      exact hf _ (hin _) _ (hin _) (hp (Nat.le_succ _))
    _ = ENNReal.ofReal (∑ i ∈ Finset.range m, (F (p (i + 1)) - F (p i))) :=
      (ENNReal.ofReal_sum_of_nonneg (fun i _ => hinc i)).symm
    _ ≤ ENNReal.ofReal (F b - F a) := by
      have htel (j : ℕ) :
          ∑ i ∈ Finset.range j, (F (p (i + 1)) - F (p i)) = F (p j) - F (p 0) := by
        induction j with
        | zero => simp
        | succ j ih => rw [Finset.sum_range_succ, ih]; ring
      rw [htel]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub
        (hF (hin m) ⟨hab, le_rfl⟩ (hin m).2) (hF ⟨le_rfl, hab⟩ (hin 0) (hin 0).1))

private theorem arcLength_of_increments {A : Type*} [LinearOrder A]
    (g : RiemannianMetric S) (f : A → M) (F : A → ℝ) {a b : A} (hab : a ≤ b)
    (hF : MonotoneOn F (Icc a b))
    (hf : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      lengthDistance g (f x) (f y) = F y - F x) :
    LoopLength.Specs.arcLength g f (Icc a b) = ENNReal.ofReal (F b - F a) := by
  refine le_antisymm (arcLength_le_of_increments g f F hab hF (fun x hx y hy h => (hf x hx y hy h).le)) ?_
  rw [← hf a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab]
  exact arcLength_distance_le g f hab

omit [PreconnectedSpace M] in
private theorem homotopy_of_close (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (connector : C(ClosePairs g δ × I, M)) (hc : IsShortConnector g C δ connector)
    (α β : Loop M) (hab : ∀ t : I, lengthDistance g (α.2 t) (β.2 t) ≤ 2 * δ) :
    freelyHomotopic α β := by
  let z (t : I) : ClosePairs g δ := ⟨(α.2 t, β.2 t), hab t⟩
  have hz : Continuous z :=
    (α.2.continuous.prodMk β.2.continuous).subtype_mk _
  let H : C(I × I, M) := ⟨fun p => connector (z p.2, p.1),
    connector.continuous.comp ((hz.comp continuous_snd).prodMk continuous_fst)⟩
  refine ⟨H, fun t => hc.source (z t), fun t => hc.target (z t), ?_⟩
  intro s
  have heq : z 0 = z 1 :=
    Subtype.ext (Prod.ext (α.2.source.trans α.2.target.symm) (β.2.source.trans β.2.target.symm))
  change connector (z 0, s) = connector (z 1, s)
  rw [heq]

private theorem arcLength_congr {A : Type*} [LinearOrder A] (g : RiemannianMetric S)
    {f h : A → M} {J : Set A} (heq : EqOn f h J) :
    LoopLength.Specs.arcLength g f J = LoopLength.Specs.arcLength g h J := by
  convert LoopLength.monotone_parameter g h f id J (monotone_id.monotoneOn J) heq using 1
  rw [image_id]

/-- A small interval of a finite-length class minimizer has no length to
spare. The competitor agrees outside the interval and is homotopic through
short connectors to the original loop. -/
private theorem minimizing_subarc (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (hδ : 0 < δ)
    (connector : C(ClosePairs g δ × I, M)) (hc : IsShortConnector g C δ connector)
    (α : Loop M) (hfinite : Geo0701.FreeLoops.Specs.length g α ≠ ⊤)
    (hmin : ∀ β : Loop M, freelyHomotopic α β →
      Geo0701.FreeLoops.Specs.length g α ≤ Geo0701.FreeLoops.Specs.length g β)
    {a b : I} (hab : a < b)
    (hdiam : ∀ t ∈ Icc a b, lengthDistance g (α.2 a) (α.2 t) ≤ δ) :
    LoopLength.Specs.arcLength g (fun t : I => α.2 t) (Icc a b) =
      ENNReal.ofReal (lengthDistance g (α.2 a) (α.2 b)) := by
  let D := lengthDistance g (α.2 a) (α.2 b)
  have hd : D ≤ δ := hdiam b ⟨hab.le, le_rfl⟩
  let z : ClosePairs g δ := ⟨(α.2 a, α.2 b), hd.trans (by linarith)⟩
  have hpos : 0 < (b : ℝ) - a := sub_pos.mpr hab
  let f (t : I) := ((t : ℝ) - a) / ((b : ℝ) - a)
  let θ (t : I) := projIcc 0 1 zero_le_one (f t)
  have hθa : θ a = 0 := by
    have : f a = 0 := by simp [f]
    simp [θ, this]
  have hθb : θ b = 1 := by
    have : f b = 1 := div_self hpos.ne'
    simp [θ, this]
  have hθ : Monotone θ := by
    intro u w huw
    change (u : ℝ) ≤ (w : ℝ) at huw
    exact monotone_projIcc zero_le_one (div_le_div_of_nonneg_right (sub_le_sub_right huw _) hpos.le)
  let c (t : I) := connector (z, θ t)
  have hca : c a = α.2 a := by rw [show c a = connector (z, θ a) from rfl, hθa, hc.source]
  have hcb : c b = α.2 b := by rw [show c b = connector (z, θ b) from rfl, hθb, hc.target]
  have hcont : Continuous c := by
    have hf : Continuous f := (continuous_subtype_val.sub continuous_const).div_const _
    exact connector.continuous.comp (continuous_const.prodMk (continuous_projIcc.comp hf))
  let tail (t : I) := if t ≤ b then c t else α.2 t
  have htail : Continuous tail :=
    hcont.if_le α.2.continuous continuous_id continuous_const (by intro t ht; subst t; exact hcb)
  let p (t : I) := if t ≤ a then α.2 t else tail t
  have hp : Continuous p :=
    α.2.continuous.if_le htail continuous_id continuous_const (by
      intro t ht
      subst t
      simpa [tail, hab.le] using hca.symm)
  have hleft (t : I) (ht : t ≤ a) : p t = α.2 t := ite_eq_left ht
  have hright (t : I) (ht : b ≤ t) : p t = α.2 t := by
    rcases eq_or_lt_of_le ht with rfl | ht
    · simp [p, tail, not_le.mpr hab, hcb]
    · simp [p, tail, not_le.mpr (hab.trans ht), not_le.mpr ht]
  have hmid (t : I) (ht : t ∈ Icc a b) : p t = c t := by
    rcases eq_or_lt_of_le ht.1 with rfl | ha
    · simpa [p] using hca.symm
    · simp [p, not_le.mpr ha, tail, ht.2]
  let β : Loop M := ⟨α.1, {
    toFun := p
    continuous_toFun := hp
    source' := (hleft 0 bot_le).trans α.2.source
    target' := (hright 1 le_top).trans α.2.target }⟩
  have hclose (t : I) : lengthDistance g (α.2 t) (β.2 t) ≤ 2 * δ := by
    change lengthDistance g (α.2 t) (p t) ≤ 2 * δ
    by_cases hl : t < a
    · rw [hleft t hl.le, lengthDistance_self]
      linarith
    by_cases hr : b < t
    · rw [hright t hr.le, lengthDistance_self]
      linarith
    have ht : t ∈ Icc a b := ⟨le_of_not_gt hl, le_of_not_gt hr⟩
    rw [hmid t ht]
    have hdist := connector_distance g C hC connector hc z 0 (θ t) bot_le
    rw [hc.source] at hdist
    change lengthDistance g (α.2 a) (c t) = ((θ t : ℝ) - 0) * D at hdist
    have hbound : ((θ t : ℝ) - 0) * D ≤ D := by
      rw [sub_zero]
      exact mul_le_of_le_one_left (lengthDistance_nonneg g _ _) (θ t).2.2
    exact (lengthDistance_triangle g (α.2 t) (α.2 a) (c t)).trans
      (by rw [lengthDistance_comm g (α.2 t), hdist]; linarith [hdiam t ht])
  have hminβ := hmin β (homotopy_of_close g C connector hc α β hclose)
  have hmiddle : LoopLength.Specs.arcLength g c (Icc a b) = ENNReal.ofReal D := by
    have heq := arcLength_of_increments g c (fun t => (θ t : ℝ) * D) hab.le
      (fun t _ u _ htu => mul_le_mul_of_nonneg_right (hθ htu) (lengthDistance_nonneg g _ _))
      (fun t _ u _ htu => (connector_distance g C hC connector hc z (θ t) (θ u) (hθ htu)).trans
        (sub_mul _ _ _))
    simpa only [hθa, hθb, show ((0 : I) : ℝ) = 0 from rfl, show ((1 : I) : ℝ) = 1 from rfl,
      one_mul, zero_mul, sub_zero] using heq
  have split (γ : Loop M) :
      Geo0701.FreeLoops.Specs.length g γ =
        (LoopLength.Specs.arcLength g (fun t : I => γ.2 t) (Icc 0 a) +
          LoopLength.Specs.arcLength g (fun t : I => γ.2 t) (Icc a b)) +
            LoopLength.Specs.arcLength g (fun t : I => γ.2 t) (Icc b 1) := by
    rw [LoopLength.loop_length, unitInterval.univ_eq_Icc,
      LoopLength.subarc_add g _ (show (0 : I) ≤ b from bot_le) (show b ≤ 1 from le_top),
      LoopLength.subarc_add g _ (show (0 : I) ≤ a from bot_le) hab.le]
  have hleftLength : LoopLength.Specs.arcLength g (fun t : I => β.2 t) (Icc 0 a) =
      LoopLength.Specs.arcLength g (fun t : I => α.2 t) (Icc 0 a) :=
    arcLength_congr g (fun _ ht => hleft _ ht.2)
  have hrightLength : LoopLength.Specs.arcLength g (fun t : I => β.2 t) (Icc b 1) =
      LoopLength.Specs.arcLength g (fun t : I => α.2 t) (Icc b 1) :=
    arcLength_congr g (fun _ ht => hright _ ht.1)
  have hmidLength : LoopLength.Specs.arcLength g (fun t : I => β.2 t) (Icc a b) =
      LoopLength.Specs.arcLength g c (Icc a b) := arcLength_congr g (fun _ ht => hmid _ ht)
  rw [split α] at hfinite
  rw [split α, split β, hleftLength, hrightLength, hmidLength, hmiddle] at hminβ
  have hcancel {l m r d : ℝ≥0∞} (hfin : (l + m) + r ≠ ⊤) (hd : d ≠ ⊤)
      (h : (l + m) + r ≤ (l + d) + r) : m ≤ d := by
    simp only [ne_eq, ENNReal.add_eq_top, not_or] at hfin
    have ⟨⟨hl, hm⟩, hr⟩ := hfin
    have hreal := ENNReal.toReal_mono (by simp [hl, hr, hd]) h
    rw [ENNReal.toReal_add (by simp [hl, hm]) hr, ENNReal.toReal_add (by simp [hl, hd]) hr,
      ENNReal.toReal_add hl hm, ENNReal.toReal_add hl hd] at hreal
    rw [← ENNReal.ofReal_toReal hm, ← ENNReal.ofReal_toReal hd]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact le_antisymm (hcancel hfinite ENNReal.ofReal_ne_top hminβ)
    (arcLength_distance_le g _ hab.le)

private noncomputable def unitNode {k : ℕ} (j : Fin (k + 2)) : I :=
  ⟨node j, by
    have hN : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hj : (j.val : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    simpa only [node, Nat.cast_succ] using
      (show (j.val : ℝ) / ((k : ℝ) + 1) ∈ Icc 0 1 from
        ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_le_one hN).2 hj⟩)⟩

private theorem unitNode_mono {k : ℕ} : Monotone (@unitNode k) := by
  intro i j hij
  change node i ≤ node j
  apply div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg _)

private theorem unitNode_zero {k : ℕ} : unitNode (0 : Fin (k + 2)) = 0 := by
  apply Subtype.ext
  simp [unitNode, node]

private theorem unitNode_last {k : ℕ} : unitNode (Fin.last (k + 1)) = 1 := by
  apply Subtype.ext
  have hN : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  simp [unitNode, node, hN.ne']

private theorem edgeTime_left (i : Fin (k + 1)) {t : I}
    (ht : t ≤ unitNode i.castSucc) : edgeTime i t = 0 := by
  apply projIcc_of_le_left
  change (t : ℝ) ≤ (i.val : ℝ) / ((k + 1 : ℕ) : ℝ) at ht
  have hN : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  linarith [(le_div_iff₀ hN).mp ht, mul_comm (t : ℝ) ((k + 1 : ℕ) : ℝ)]

private theorem edgeTime_right (i : Fin (k + 1)) {t : I}
    (ht : unitNode i.succ ≤ t) : edgeTime i t = 1 := by
  apply projIcc_of_right_le
  change ((i.val + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ (t : ℝ) at ht
  have hN : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hh := (div_le_iff₀ hN).mp ht
  rw [mul_comm] at hh
  rw [Nat.cast_add, Nat.cast_one] at hh
  linarith

/-- Partition length up to any original time equals the sum of the lengths
of the traversed fractions of the edges. -/
private theorem polygon_prefix_length
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (hδ : 0 < δ) (connector : C(ClosePairs g δ × I, M)) (hc : IsShortConnector g C δ connector)
    (v : ShortTuples g δ k) (α : Loop M)
    (hv : IsPolygon g hδ connector v (fun t => α.2 t)) (t : I) :
    LoopLength.Specs.arcLength g (fun u : I => α.2 u) (Icc 0 t) =
      ENNReal.ofReal (Specs.arclengthTime g v t) := by
  let p (i : ℕ) : I := min t (unitNode (k := k) ⟨min i (k + 1), by omega⟩)
  have hp : Monotone p := fun _ _ hij => min_le_min_left _ (unitNode_mono (min_le_min_right _ hij))
  have p0 : p 0 = 0 := by simp [p, unitNode_zero]
  have plast : p (k + 1) = t := by
    have hindex : (⟨k + 1, Nat.lt_succ_self _⟩ : Fin (k + 2)) = Fin.last (k + 1) := rfl
    simp [p, hindex, unitNode_last, show t ≤ (1 : I) from le_top]
  have hsplit := LoopLength.subdivision g (fun u : I => α.2 u) p hp (k + 1)
  rw [p0, plast] at hsplit
  rw [hsplit]
  rw [← Fin.sum_univ_eq_sum_range (fun i => LoopLength.Specs.arcLength g (fun u : I => α.2 u)
    (Icc (p i) (p (i + 1)))) (k + 1), Specs.arclengthTime,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (show 0 ≤ Specs.edgeLength g v i from lengthDistance_nonneg g _ _) (edgeTime i t).2.1)]
  apply Finset.sum_congr rfl
  intro i _
  have h₁ : p i.val = min t (unitNode i.castSucc) := by
    dsimp only [p]
    congr 2
    exact Fin.ext (min_eq_left (Nat.le_of_lt i.isLt))
  have h₂ : p (i.val + 1) = min t (unitNode i.succ) := by
    dsimp only [p]
    congr 2
    exact Fin.ext (min_eq_left (Nat.succ_le_of_lt i.isLt))
  have hn : unitNode i.castSucc ≤ unitNode i.succ := unitNode_mono (Nat.le_succ _)
  rw [h₁, h₂]
  by_cases ha : t ≤ unitNode i.castSucc
  · rw [min_eq_left ha, min_eq_left (ha.trans hn), edgeTime_left i ha]
    change LoopLength.Specs.arcLength g (fun u : I => α.2 u) (Icc t t) =
      ENNReal.ofReal (Specs.edgeLength g v i * 0)
    rw [mul_zero, ENNReal.ofReal_zero]
    apply LoopLength.constant_arc
    rw [Icc_self, image_singleton]
    exact subsingleton_singleton
  have ha' := le_of_not_ge ha
  rw [min_eq_right ha']
  let b := min t (unitNode i.succ)
  have hsub : Icc (unitNode i.castSucc) b ⊆ Icc (unitNode i.castSucc) (unitNode i.succ) :=
    fun _ hu => ⟨hu.1, hu.2.trans (min_le_right _ _)⟩
  let D := Specs.edgeLength g v i
  have heq := arcLength_of_increments g (fun u : I => α.2 u)
    (fun u => (edgeTime i u : ℝ) * D) (a := unitNode i.castSucc) (b := b) (le_min ha' hn)
    (fun s _ r _ hsr => mul_le_mul_of_nonneg_right (edgeTime_monotone i hsr)
      (lengthDistance_nonneg g _ _))
    (by
      intro s hs r hr hsr
      have hvs : α.2 s = connector (edgePair g hδ v i, edgeTime i s) := hv i s (hsub hs)
      have hvr : α.2 r = connector (edgePair g hδ v i, edgeTime i r) := hv i r (hsub hr)
      rw [hvs, hvr]
      exact (connector_distance g C hC connector hc _ _ _ (edgeTime_monotone i hsr)).trans
        (sub_mul _ _ _))
  have htime : edgeTime i b = edgeTime i t := by
    rcases le_total t (unitNode i.succ) with ht | ht
    · rw [show b = t from min_eq_left ht]
    · rw [show b = unitNode i.succ from min_eq_right ht, edgeTime_right i le_rfl, edgeTime_right i ht]
  rw [edgeTime_left i le_rfl, htime] at heq
  change _ = ENNReal.ofReal ((edgeTime i t : ℝ) * D - 0 * D) at heq
  simpa only [b, D, zero_mul, sub_zero, mul_comm (Specs.edgeLength g v i)] using heq

private theorem arclength_loop
    (g : RiemannianMetric S) (v : ShortTuples g δ k) (α : Loop M) {L : ℝ}
    (hL : 0 < L) (hL' : L = ∑ i, Specs.edgeLength g v i)
    (hpref : ∀ t : I, LoopLength.Specs.arcLength g (fun u : I => α.2 u) (Icc 0 t) =
      ENNReal.ofReal (Specs.arclengthTime g v t)) :
    ∃ (β : Loop M) (φ : C(I, I)), Monotone φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      (∀ t : I, (φ t : ℝ) = Specs.arclengthTime g v t / L) ∧
      (∀ t : I, α.2 t = β.2 (φ t)) ∧
      ∀ s t : I, s ≤ t →
        LoopLength.Specs.arcLength g (fun u : I => β.2 u) (Icc s t) =
          ENNReal.ofReal (L * ((t : ℝ) - s)) := by
  classical
  let elapsed := Specs.arclengthTime g v
  have hσ := arclengthTime_mono g v
  have hσ0 : elapsed 0 = 0 := arclengthTime_zero g v
  have hσ1 : elapsed 1 = L := (arclengthTime_one g v).trans hL'.symm
  have hmem (t : I) : elapsed t / L ∈ Icc 0 1 := by
    have hlo := hσ (bot_le : (0 : I) ≤ t)
    have hhi := hσ (le_top : t ≤ (1 : I))
    change elapsed 0 ≤ _ at hlo
    change _ ≤ elapsed 1 at hhi
    rw [hσ0] at hlo
    rw [hσ1] at hhi
    exact ⟨div_nonneg hlo hL.le, (div_le_one hL).2 hhi⟩
  let φ : C(I, I) :=
    ⟨fun t => ⟨elapsed t / L, hmem t⟩, ((arclengthTime_continuous g v).div_const L).subtype_mk _⟩
  have hφ : Monotone φ := fun _ _ hst => div_le_div_of_nonneg_right (hσ hst) hL.le
  have h0 : φ 0 = 0 := Subtype.ext (by change elapsed 0 / L = 0; rw [hσ0, zero_div])
  have h1 : φ 1 = 1 := Subtype.ext (by change elapsed 1 / L = 1; rw [hσ1, div_self hL.ne'])
  have hsurj : Function.Surjective φ := by
    have hi := intermediate_value_Icc (show (0 : I) ≤ 1 from bot_le) φ.continuous.continuousOn
    rw [h0, h1, ← unitInterval.univ_eq_Icc] at hi
    intro t
    obtain ⟨s, _, hs⟩ := hi (mem_univ t)
    exact ⟨s, hs⟩
  have hlen (s t : I) (hst : s ≤ t) :
      LoopLength.Specs.arcLength g (fun u : I => α.2 u) (Icc s t) =
        ENNReal.ofReal (elapsed t - elapsed s) := by
    have ha := LoopLength.subarc_add g (fun u : I => α.2 u) (show (0 : I) ≤ s from bot_le) hst
    rw [hpref t, hpref s] at ha
    have hn : LoopLength.Specs.arcLength g (fun u : I => α.2 u) (Icc s t) ≠ ⊤ := by
      intro ht
      simp [ht] at ha
    have hr := congrArg ENNReal.toReal ha
    have hnon (u : I) : 0 ≤ elapsed u := hσ0 ▸ hσ (show (0 : I) ≤ u from bot_le)
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hn, ENNReal.toReal_ofReal (hnon t),
      ENNReal.toReal_ofReal (hnon s)] at hr
    rw [← ENNReal.ofReal_toReal hn, ← sub_eq_of_eq_add' hr]
  have hdist (s t : I) (hst : s ≤ t) :
      lengthDistance g (α.2 s) (α.2 t) ≤ elapsed t - elapsed s := by
    have h := arcLength_distance_le g (fun u : I => α.2 u) hst
    rw [hlen s t hst] at h
    exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (hσ hst))).1 h
  have hdistAbs (s t : I) :
      lengthDistance g (α.2 s) (α.2 t) ≤ |elapsed t - elapsed s| := by
    rcases le_total s t with h | h
    · exact (hdist s t h).trans (le_abs_self _)
    · rw [lengthDistance_comm]
      exact (hdist t s h).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  have hfiber {s t : I} (he : φ s = φ t) : α.2 s = α.2 t := by
    have he' : elapsed s = elapsed t := (div_left_inj' hL.ne').mp (congrArg Subtype.val he)
    have h := hdistAbs s t
    rw [he', sub_self, abs_zero] at h
    exact (lengthDistance_eq_zero_iff g _ _).1 (le_antisymm h (lengthDistance_nonneg g _ _))
  let ψ (t : I) := (hsurj t).choose
  have hψ (t : I) : φ (ψ t) = t := (hsurj t).choose_spec
  let f (t : I) := α.2 (ψ t)
  have hfac (t : I) : α.2 t = f (φ t) := hfiber (hψ (φ t)).symm
  have hbound (s t : I) : lengthDistance g (f s) (f t) ≤ L * |(t : ℝ) - s| := by
    have hσψ (u : I) : elapsed (ψ u) = L * (u : ℝ) := by
      have hu : elapsed (ψ u) / L = (u : ℝ) := congrArg Subtype.val (hψ u)
      rw [mul_comm, ← hu, div_mul_cancel₀ _ hL.ne']
    have h := hdistAbs (ψ s) (ψ t)
    rw [hσψ s, hσψ t, ← mul_sub, abs_mul, abs_of_pos hL] at h
    exact h
  have hcont : Continuous f := by
    obtain ⟨d, ht, hd⟩ := lengthDistance_metric g
    let := d.replaceTopology ht.symm
    apply Metric.continuous_iff.mpr
    intro s ε hε
    refine ⟨ε / L, div_pos hε hL, fun t ht => ?_⟩
    change |(t : ℝ) - s| < ε / L at ht
    have hlt := (lt_div_iff₀ hL).1 ht
    change @dist M d.toDist (f t) (f s) < ε
    rw [hd, lengthDistance_comm]
    exact (hbound s t).trans_lt (by linarith [mul_comm L |(t : ℝ) - s|])
  have hclosed : f 0 = f 1 := by
    have ha := hfac 0
    have hb := hfac 1
    rw [h0] at ha
    rw [h1] at hb
    exact ha.symm.trans (α.2.source.trans (α.2.target.symm.trans hb))
  let β : Loop M := ⟨f 0, ⟨⟨f, hcont⟩, rfl, hclosed.symm⟩⟩
  refine ⟨β, φ, hφ, h0, h1, fun _ => rfl, hfac, ?_⟩
  intro s t hst
  by_cases he : s = t
  · subst t
    have hz : (s : ℝ) - (s : ℝ) = 0 := sub_self _
    rw [hz, mul_zero, ENNReal.ofReal_zero]
    apply LoopLength.constant_arc
    rw [Icc_self, image_singleton]
    exact subsingleton_singleton
  obtain ⟨x, hx⟩ := hsurj s
  obtain ⟨y, hy⟩ := hsurj t
  have hxy : x ≤ y := by
    by_contra! h
    exact he (le_antisymm hst (by simpa [hx, hy] using hφ h.le))
  have himage : φ '' Icc x y = Icc s t := by
    apply subset_antisymm
    · rintro _ ⟨u, hu, rfl⟩
      rw [← hx, ← hy]
      exact ⟨hφ hu.1, hφ hu.2⟩
    · simpa [hx, hy] using intermediate_value_Icc hxy φ.continuous.continuousOn
  have heq := LoopLength.monotone_parameter g (fun u : I => β.2 u) (fun u : I => α.2 u) φ
    (Icc x y) (hφ.monotoneOn _) (fun u _ => hfac u)
  rw [himage, hlen x y hxy] at heq
  have hφmul (u : I) : L * (φ u : ℝ) = elapsed u := by
    change L * (elapsed u / L) = elapsed u
    rw [mul_comm, div_mul_cancel₀ _ hL.ne']
  rw [← heq, mul_sub, ← hx, ← hy, hφmul y, hφmul x]

omit [PreconnectedSpace M] in
/-- A connector whose endpoints are distance `b - a` apart can be traversed
at unit speed on exactly `[a,b]`, with a geodesic phase on a larger interval. -/
private theorem unit_connector (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (connector : C(ClosePairs g δ × I, M)) (hc : IsShortConnector g C δ connector)
    (z : ClosePairs g δ) {a b : ℝ} (hab : a < b)
    (hd : lengthDistance g z.val.1 z.val.2 = b - a) :
    ∃ (J : D13Unified.OpenTimeInterval) (q : ℝ → Phase S),
      Icc a b ⊆ J.carrier ∧ IsGeodesicOn S C J.carrier q ∧
      (q a).1 = z.val.1 ∧ (q b).1 = z.val.2 ∧
      (∀ t ∈ Icc a b, tangentNorm g (q t).1 (q t).2 = 1) ∧
      ∀ u : I, (q (a + (b-a) * (u : ℝ))).1 = connector (z, u) := by
  obtain ⟨γ, K, p, _, hK, hp, htrace⟩ := hc.realizes z
  let d := b - a
  have hdpos : 0 < d := sub_pos.mpr hab
  let f (t : ℝ) := d⁻¹ * t + -(d⁻¹ * a)
  have hf : Monotone f := fun _ _ hst =>
    add_le_add_left (mul_le_mul_of_nonneg_left hst (inv_nonneg.mpr hdpos.le)) _
  have hf₀ : f a = 0 := by simp [f]
  have hf₁ : f b = 1 := by
    change d⁻¹ * b + -(d⁻¹ * a) = 1
    rw [← sub_eq_add_neg, ← mul_sub, inv_mul_cancel₀ hdpos.ne']
  have hdom (t : ℝ) (ht : t ∈ Icc a b) : f t ∈ Icc 0 1 :=
    ⟨hf₀ ▸ hf ht.1, hf₁ ▸ hf ht.2⟩
  let J : D13Unified.OpenTimeInterval :=
    { carrier := f ⁻¹' K.carrier
      nonempty := ⟨a, hK (hdom a ⟨le_rfl, hab.le⟩)⟩
      ordConnected := ⟨fun _ hx _ hy _ hz => K.ordConnected.out hx hy ⟨hf hz.1, hf hz.2⟩⟩
      isOpen := K.isOpen.preimage (by dsimp [f]; fun_prop) }
  let q := affineCurve S p d⁻¹ (-(d⁻¹ * a))
  have hpos (t : ℝ) (ht : t ∈ Icc a b) :
      (q t).1 = connector (z, ⟨f t, hdom t ht⟩) :=
    ((htrace ⟨f t, hdom t ht⟩).1.trans (htrace ⟨f t, hdom t ht⟩).2.1).symm
  refine ⟨J, q, fun t ht => hK (hdom t ht),
    C0105.affine_geodesic S C K.carrier p d⁻¹ (-(d⁻¹ * a)) hp, ?_, ?_, ?_, ?_⟩
  · rw [hpos a ⟨le_rfl, hab.le⟩, show (⟨f a, _⟩ : I) = 0 from Subtype.ext hf₀, hc.source]
  · rw [hpos b ⟨hab.le, le_rfl⟩, show (⟨f b, _⟩ : I) = 1 from Subtype.ext hf₁, hc.target]
  · intro t ht
    change tangentNorm g (p (f t)).1 (d⁻¹ • (p (f t)).2) = 1
    rw [P202.Geometry.SmoothMetrics.tangentNorm_smul, abs_of_pos (inv_pos.mpr hdpos),
      (htrace ⟨f t, hdom t ht⟩).2.2, hd, inv_mul_cancel₀ hdpos.ne']
  · intro u
    let t := a + d * (u : ℝ)
    have ht : t ∈ Icc a b := by
      have hl := mul_nonneg hdpos.le u.2.1
      have hh := mul_le_of_le_one_right hdpos.le u.2.2
      exact ⟨by dsimp [t]; linarith, by dsimp [t] at *; dsimp [d] at hh ⊢; linarith⟩
    have hfu : f t = (u : ℝ) := by
      change d⁻¹ * (a + d * (u : ℝ)) + -(d⁻¹ * a) = u
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hdpos.ne', one_mul]
      ring
    exact (hpos t ht).trans (congrArg (fun x : I => connector (z, x)) (Subtype.ext hfu))

/-- A short metric isometric arc is the trace of a unit-speed geodesic.
At each intermediate point the two connectors saturate the triangle
inequality, so the minimizing no-corner theorem joins them. Convex normal
uniqueness identifies the joined trace with the original endpoint connector. -/
private theorem isometric_arc_geodesic
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (connector : C(ClosePairs g δ × I, M)) (hc : IsShortConnector g C δ connector)
    (hsmall : SmallNeighborhoods g C δ) (f : ℝ → M) {B : ℝ}
    (hB : 0 < B) (hBδ : B ≤ 2 * δ)
    (hf : ∀ s ∈ Icc 0 B, ∀ t ∈ Icc 0 B, s ≤ t → lengthDistance g (f s) (f t) = t - s) :
    ∃ (J : D13Unified.OpenTimeInterval) (p : ℝ → Phase S),
      Icc 0 B ⊆ J.carrier ∧ IsGeodesicOn S C J.carrier p ∧
      EqOn (fun t => (p t).1) f (Icc 0 B) ∧
      ∀ t ∈ Icc 0 B, tangentNorm g (p t).1 (p t).2 = 1 := by
  have h0 : (0 : ℝ) ∈ Icc 0 B := ⟨le_rfl, hB.le⟩
  have h1 : B ∈ Icc 0 B := ⟨hB.le, le_rfl⟩
  have h01 := hf 0 h0 B h1 hB.le
  obtain ⟨o, U, hU, ho⟩ := hsmall (f '' Icc 0 B) (by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rcases le_total s t with h | h
    · rw [hf s hs t ht h]
      linarith [ht.2, hs.1]
    · rw [lengthDistance_comm, hf t ht s hs h]
      linarith [hs.2, ht.1])
  let z : ClosePairs g δ := ⟨(f 0, f B), by change lengthDistance g (f 0) (f B) ≤ 2 * δ; rw [h01]; linarith⟩
  obtain ⟨J, p, hJ, hp, hp0, hp1, hunit, htrace⟩ := unit_connector g C connector hc z hB h01
  refine ⟨J, p, hJ, hp, ?_, hunit⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h | ht0
  · subst t
    exact hp0
  rcases eq_or_lt_of_le ht.2 with h | ht1
  · subst t
    exact hp1
  have h0t := hf 0 h0 t ht ht0.le
  have ht1' := hf t ht B h1 ht1.le
  let z₁ : ClosePairs g δ := ⟨(f 0, f t), by change lengthDistance g (f 0) (f t) ≤ 2 * δ; rw [h0t]; linarith⟩
  let z₂ : ClosePairs g δ := ⟨(f t, f B), by change lengthDistance g (f t) (f B) ≤ 2 * δ; rw [ht1']; linarith⟩
  obtain ⟨I₁, q, hI₁, hq, hq0, hqt, hqu, _⟩ := unit_connector g C connector hc z₁ ht0 h0t
  obtain ⟨I₂, r, hI₂, hr, hrt, hrB, hru, _⟩ := unit_connector g C connector hc z₂ ht1 ht1'
  have htime : t + (B - t) = B := by ring
  have hI₂' : Icc t (t + (B - t)) ⊆ I₂.carrier := by rwa [htime]
  have hmeet := minimizing_two_geodesics_phase_match g C hC I₁ I₂ q r hq hr ht0
    (sub_pos.mpr ht1) hI₁ hI₂' (hqt.trans hrt.symm) (hqu t ⟨ht0.le, le_rfl⟩)
    (hru t ⟨le_rfl, ht1.le⟩) (by rw [hq0, hqt, h0t, sub_zero])
    (by rw [htime, hq0, hrB, h01, sub_zero])
  have hn₁ := hI₁ ⟨ht0.le, le_rfl⟩
  have hn₂ := hI₂ ⟨le_rfl, ht1.le⟩
  obtain ⟨K, w, hK, hw, hwq, hwr, _⟩ :=
    P202.Geometry.GeodesicCriticalityCorners.geodesic_gluing g C hC I₁ I₂ q r hq hr t
      ⟨hn₁, hn₂⟩ hmeet
  have hKa : (0 : ℝ) ∈ K.carrier := hK (Or.inl (hI₁ ⟨le_rfl, ht0.le⟩))
  have hKb : B ∈ K.carrier := hK (Or.inr (hI₂ ⟨ht1.le, le_rfl⟩))
  have hw0 : (w 0).1 = f 0 := by rw [hwq (hI₁ ⟨le_rfl, ht0.le⟩), hq0]
  have hwB : (w B).1 = f B := by rw [hwr (hI₂ ⟨ht1.le, le_rfl⟩), hrB]
  have hwunit : tangentNorm g (w 0).1 (w 0).2 = 1 := by
    rw [hwq (hI₁ ⟨le_rfl, ht0.le⟩), hqu 0 ⟨le_rfl, ht0.le⟩]
  let A : D13Unified.OpenTimeInterval :=
    { carrier := affineDomain K.carrier B 0
      nonempty := ⟨0, by simpa [affineDomain] using hKa⟩
      ordConnected := ⟨fun x hx y hy v hv =>
        K.ordConnected.out hx hy
          ⟨add_le_add_left (mul_le_mul_of_nonneg_left hv.1 hB.le) _,
           add_le_add_left (mul_le_mul_of_nonneg_left hv.2 hB.le) _⟩⟩
      isOpen := K.isOpen.preimage (by fun_prop : Continuous (fun s : ℝ => B * s + 0)) }
  let W := affineCurve S w B 0
  have hW := C0105.affine_geodesic S C K.carrier w B 0 hw
  have hA : Icc 0 1 ⊆ A.carrier := by
    intro u hu
    change B * u + 0 ∈ K.carrier
    rw [add_zero]
    exact K.ordConnected.out hKa hKb ⟨mul_nonneg hB.le hu.1, mul_le_of_le_one_right hB.le hu.2⟩
  obtain ⟨c, hcw, hlen⟩ :=
    P202.Geometry.MetricGeodesicCompleteness.geodesic_segment_length g C hC A W hW
      zero_le_one (hA (left_mem_Icc.mpr zero_le_one)) (hA (right_mem_Icc.mpr zero_le_one))
  have hW0 : c 0 = f 0 := by rw [hcw]; simpa [W, affineCurve] using hw0
  have hW1 : c 1 = f B := by rw [hcw]; simpa [W, affineCurve] using hwB
  have hWlen : length g c = B := by
    rw [hlen]
    change (1 - 0) * tangentNorm g (w (B * 0 + 0)).1 (B • (w (B * 0 + 0)).2) = B
    rw [mul_zero, add_zero, P202.Geometry.SmoothMetrics.tangentNorm_smul, abs_of_pos hB, hwunit]
    ring
  have hminW : P202.ConvexNormalData.IsMinimizingGeodesic S g C (f 0) (f B) c := by
    refine ⟨hW0, hW1, ⟨W, fun s hs => hW s (hA hs), fun s _ => hcw s⟩, ?_⟩
    rw [hWlen]
    exact (h01.trans (sub_zero B)).symm
  obtain ⟨γ, _, _, hγ, _, _, hγtrace⟩ := hc.realizes z
  obtain ⟨segment, hsegment, _⟩ := ho.2.2.2
  have huniq := (hsegment (f 0) (hU ⟨0, h0, rfl⟩) (f B) (hU ⟨B, h1, rfl⟩)).2.2.1
  let u : I := ⟨t / B, div_nonneg ht0.le hB.le, (div_le_one hB).2 ht1.le⟩
  have hu : B * (u : ℝ) = t := by
    change B * (t / B) = t
    rw [mul_comm, div_mul_cancel₀ _ hB.ne']
  have hval := htrace u
  rw [zero_add, sub_zero, hu] at hval
  change (p t).1 = f t
  rw [hval, (hγtrace u).1, huniq γ hγ u.2, ← huniq c hminW u.2, hcw u]
  change (w (B * (u : ℝ) + 0)).1 = f t
  rw [hu, add_zero, hwq hn₁, hqt]

private theorem rotate_arclength (g : RiemannianMetric S) (β η : Loop M) (r : I)
    (hrot : ∀ t : I, η.2 t = LoopLength.Specs.rotationValue β r t) {L : ℝ} (hL : 0 < L)
    (hlen : ∀ s t : I, s ≤ t → LoopLength.Specs.arcLength g (fun u : I => β.2 u) (Icc s t) =
      ENNReal.ofReal (L * ((t : ℝ) - s))) :
    ∀ s t : I, s ≤ t → LoopLength.Specs.arcLength g (fun u : I => η.2 u) (Icc s t) =
      ENNReal.ofReal (L * ((t : ℝ) - s)) := by
  have hdist (s t : I) (hst : s ≤ t) : lengthDistance g (β.2 s) (β.2 t) ≤ L * ((t : ℝ) - s) := by
    have h := arcLength_distance_le g (fun u : I => β.2 u) hst
    rw [hlen s t hst] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL.le (sub_nonneg.mpr hst))).1 h
  let m : I := ⟨1 - (r : ℝ), sub_nonneg.mpr r.2.2, sub_le_self 1 r.2.1⟩
  have hleft (s : I) (hs : s ≤ m) :
      η.2 s = β.2 (projIcc 0 1 zero_le_one ((r : ℝ) + s)) := by
    change (s : ℝ) ≤ 1 - (r : ℝ) at hs
    rw [hrot, LoopLength.Specs.rotationValue, ite_eq_left (by linarith : (r : ℝ) + s ≤ 1)]
  have hright (s : I) (hs : m ≤ s) :
      η.2 s = β.2 (projIcc 0 1 zero_le_one ((r : ℝ) + s - 1)) := by
    change 1 - (r : ℝ) ≤ (s : ℝ) at hs
    by_cases h : (r : ℝ) + s ≤ 1
    · have he : (r : ℝ) + s = 1 := by linarith
      rw [hleft s (show (s : ℝ) ≤ 1 - (r : ℝ) by linarith), he, sub_self, projIcc_right, projIcc_left]
      exact β.2.target.trans β.2.source.symm
    · rw [hrot, LoopLength.Specs.rotationValue, ite_eq_right h]
  have hleftDist (s t : I) (hst : s ≤ t) (ht : t ≤ m) :
      lengthDistance g (η.2 s) (η.2 t) ≤ L * ((t : ℝ) - s) := by
    have hmem (u : I) (hu : u ≤ m) : (r : ℝ) + u ∈ Icc 0 1 := by
      change (u : ℝ) ≤ 1 - (r : ℝ) at hu
      exact ⟨add_nonneg r.2.1 u.2.1, by linarith⟩
    rw [hleft s (hst.trans ht), hleft t ht, projIcc_of_mem zero_le_one (hmem s (hst.trans ht)),
      projIcc_of_mem zero_le_one (hmem t ht)]
    have h := hdist ⟨_, hmem s (hst.trans ht)⟩ ⟨_, hmem t ht⟩
      (show (r : ℝ) + s ≤ (r : ℝ) + t from add_le_add_right (show (s : ℝ) ≤ (t : ℝ) from hst) _)
    exact h.trans (le_of_eq (by dsimp; ring))
  have hrightDist (s t : I) (hst : s ≤ t) (hs : m ≤ s) :
      lengthDistance g (η.2 s) (η.2 t) ≤ L * ((t : ℝ) - s) := by
    have hmem (u : I) (hu : m ≤ u) : (r : ℝ) + u - 1 ∈ Icc 0 1 := by
      change 1 - (r : ℝ) ≤ (u : ℝ) at hu
      exact ⟨by linarith, by linarith [r.2.2, u.2.2]⟩
    rw [hright s hs, hright t (hs.trans hst), projIcc_of_mem zero_le_one (hmem s hs),
      projIcc_of_mem zero_le_one (hmem t (hs.trans hst))]
    have h := hdist ⟨_, hmem s hs⟩ ⟨_, hmem t (hs.trans hst)⟩
      (show (r : ℝ) + s - 1 ≤ (r : ℝ) + t - 1 from sub_le_sub_right (add_le_add_right (show (s : ℝ) ≤ (t : ℝ) from hst) _) _)
    exact h.trans (le_of_eq (by dsimp; ring))
  have hηdist (s t : I) (hst : s ≤ t) :
      lengthDistance g (η.2 s) (η.2 t) ≤ L * ((t : ℝ) - s) := by
    by_cases ht : t ≤ m
    · exact hleftDist s t hst ht
    by_cases hs : m ≤ s
    · exact hrightDist s t hst hs
    have h := lengthDistance_triangle g (η.2 s) (η.2 m) (η.2 t)
    linarith [hleftDist s m (le_of_not_ge hs) le_rfl,
      hrightDist m t (le_of_not_ge ht) le_rfl]
  let arc (s t : I) := LoopLength.Specs.arcLength g (fun u : I => η.2 u) (Icc s t)
  have hupper (s t : I) (hst : s ≤ t) : arc s t ≤ ENNReal.ofReal (L * ((t : ℝ) - s)) := by
    rw [show L * ((t : ℝ) - s) = L * t - L * s from mul_sub ..]
    exact arcLength_le_of_increments g _ (fun u : I => L * (u : ℝ)) hst
      (fun u _ v _ h => mul_le_mul_of_nonneg_left h hL.le)
      (fun u _ v _ huv => by
        rw [← mul_sub]
        exact hηdist u v huv)
  have htot : arc 0 1 = ENNReal.ofReal L := by
    have ho := LoopLength.rotate_length g β η r hrot
    rw [LoopLength.loop_length g β, LoopLength.loop_length g η, unitInterval.univ_eq_Icc,
      hlen 0 1 bot_le] at ho
    exact ho.trans (by simp)
  intro s t hst
  have hsum : arc 0 1 = (arc 0 s + arc s t) + arc t 1 := by
    rw [show arc 0 1 = arc 0 t + arc t 1 from LoopLength.subarc_add g _ bot_le le_top,
      show arc 0 t = arc 0 s + arc s t from LoopLength.subarc_add g _ bot_le hst]
  have hn (a b : I) (hab : a ≤ b) : arc a b ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hupper a b hab)
  have hr := congrArg ENNReal.toReal (htot.symm.trans hsum)
  rw [ENNReal.toReal_ofReal hL.le, ENNReal.toReal_add (by simp [hn 0 s bot_le, hn s t hst]) (hn t 1 le_top),
    ENNReal.toReal_add (hn 0 s bot_le) (hn s t hst)] at hr
  have hrUpper (a b : I) (hab : a ≤ b) := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hupper a b hab)
  have hs := hrUpper 0 s bot_le
  have ht := hrUpper t 1 le_top
  have hst' := hrUpper s t hst
  change _ ≤ (ENNReal.ofReal (L * ((s : ℝ) - 0))).toReal at hs
  rw [ENNReal.toReal_ofReal (mul_nonneg hL.le (sub_nonneg.mpr s.2.1))] at hs
  change _ ≤ (ENNReal.ofReal (L * (1 - (t : ℝ)))).toReal at ht
  rw [ENNReal.toReal_ofReal (mul_nonneg hL.le (sub_nonneg.mpr t.2.2))] at ht
  rw [ENNReal.toReal_ofReal (mul_nonneg hL.le (sub_nonneg.mpr hst))] at hst'
  have heq : (arc s t).toReal = L * ((t : ℝ) - s) := by
    apply le_antisymm hst'
    change (arc 0 s).toReal ≤ L * ((s : ℝ) - 0) at hs
    change (arc t 1).toReal ≤ L * (1 - (t : ℝ)) at ht
    linarith [show L * ((s : ℝ) - 0) + L * ((t : ℝ) - s) + L * (1 - (t : ℝ)) = L by ring]
  change arc s t = _
  rw [← ENNReal.ofReal_toReal (hn s t hst), heq]

private noncomputable def modTime (t : ℝ) : I :=
  let hm := toIcoMod_mem_Ico (show (0 : ℝ) < 1 from zero_lt_one) 0 t
  ⟨toIcoMod zero_lt_one 0 t, hm.1, (by simpa using hm.2.le)⟩

private theorem modTime_periodic : Function.Periodic modTime 1 :=
  fun t => Subtype.ext (toIcoMod_periodic zero_lt_one 0 t)

private noncomputable def periodicTrace (β : Loop M) (t : ℝ) : M :=
  β.2 (modTime t)

omit [PreconnectedSpace M] in
private theorem periodicTrace_periodic (β : Loop M) : Function.Periodic (periodicTrace β) 1 :=
  modTime_periodic.comp (fun t => β.2 t)

omit [PreconnectedSpace M] in
private theorem periodicTrace_on_interval (β : Loop M) (t : I) : periodicTrace β t = β.2 t := by
  by_cases ht : (t : ℝ) < 1
  · have he : modTime t = t := Subtype.ext ((toIcoMod_eq_self zero_lt_one).2
      ⟨t.2.1, by simpa using ht⟩)
    exact congrArg (fun s : I => β.2 s) he
  · have he : t = 1 := Subtype.ext (le_antisymm t.2.2 (le_of_not_gt ht))
    have hzero : modTime 0 = 0 := Subtype.ext (toIcoMod_apply_left zero_lt_one 0)
    rw [he]
    change periodicTrace β 1 = β.2 1
    rw [(periodicTrace_periodic β).eq]
    exact (congrArg (fun s : I => β.2 s) hzero).trans (β.2.source.trans β.2.target.symm)

omit [PreconnectedSpace M] in
private theorem rotation_eq_periodicTrace (β : Loop M) (r u : I) :
    LoopLength.Specs.rotationValue β r u = periodicTrace β ((r : ℝ) + u) := by
  unfold LoopLength.Specs.rotationValue
  split_ifs with h
  · have hm : (r : ℝ) + u ∈ Icc 0 1 := ⟨add_nonneg r.2.1 u.2.1, h⟩
    rw [projIcc_of_mem zero_le_one hm]
    exact (periodicTrace_on_interval β ⟨_, hm⟩).symm
  · have hm : (r : ℝ) + u - 1 ∈ Icc 0 1 := ⟨by linarith, by linarith [r.2.2, u.2.2]⟩
    rw [projIcc_of_mem zero_le_one hm, ← (periodicTrace_periodic β).sub_eq ((r : ℝ) + u)]
    exact (periodicTrace_on_interval β ⟨_, hm⟩).symm

private theorem arclength_local_isometry (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (hδ : 0 < δ) (connector : C(ClosePairs g δ × I, M))
    (hc : IsShortConnector g C δ connector) (β : Loop M)
    (hmin : ∀ η : Loop M, freelyHomotopic β η →
      Geo0701.FreeLoops.Specs.length g β ≤ Geo0701.FreeLoops.Specs.length g η)
    {L : ℝ} (hL : 0 < L)
    (hlen : ∀ s t : I, s ≤ t → LoopLength.Specs.arcLength g (fun u : I => β.2 u) (Icc s t) =
      ENNReal.ofReal (L * ((t : ℝ) - s))) (T : ℝ) :
    let ε := min (L / 4) (δ / 4)
    ∀ s ∈ Icc (T-ε) (T+ε), ∀ t ∈ Icc (T-ε) (T+ε), s ≤ t →
      lengthDistance g (periodicTrace β (s / L)) (periodicTrace β (t / L)) = t - s := by
  let ε := min (L / 4) (δ / 4)
  have hεL : ε ≤ L / 4 := min_le_left _ _
  have hεδ : ε ≤ δ / 4 := min_le_right _ _
  let start := T / L - 1 / 2
  let r := modTime start
  obtain ⟨η, hη, hfree⟩ := LoopLength.rotate β r
  have hconst := rotate_arclength g β η r hη hL hlen
  have hlenη : Geo0701.FreeLoops.Specs.length g η = ENNReal.ofReal L := by
    rw [LoopLength.loop_length, unitInterval.univ_eq_Icc, hconst 0 1 bot_le]
    simp
  have hminη (ζ : Loop M) (hζ : freelyHomotopic η ζ) :
      Geo0701.FreeLoops.Specs.length g η ≤ Geo0701.FreeLoops.Specs.length g ζ := by
    rw [LoopLength.rotate_length g β η r hη]
    exact hmin ζ ((LoopClassTransport.freelyHomotopicEquivalence (M := M)).trans hfree hζ)
  have hper (u : I) : η.2 u = periodicTrace β (start + u) := by
    rw [hη, rotation_eq_periodicTrace]
    let m := toIcoDiv (show (0 : ℝ) < 1 from zero_lt_one) 0 start
    have he : (r : ℝ) + (m : ℝ) = start := by
      change toIcoMod (show (0 : ℝ) < 1 from zero_lt_one) 0 start + (m : ℝ) = start
      simpa only [zsmul_eq_mul, mul_one] using
        toIcoMod_add_toIcoDiv_zsmul (show (0 : ℝ) < 1 from zero_lt_one) 0 start
    rw [← he, add_right_comm]
    simpa only [mul_one] using ((periodicTrace_periodic β).int_mul m ((r : ℝ) + u)).symm
  have hmem (s : ℝ) (hs : s ∈ Icc (T-ε) (T+ε)) : s / L - start ∈ Icc 0 1 := by
    have hl : -(1 / 4 : ℝ) ≤ (s - T) / L := (le_div_iff₀ hL).2 (by linarith [hs.1])
    have hh : (s - T) / L ≤ (1 / 4 : ℝ) := (div_le_iff₀ hL).2 (by linarith [hs.2])
    rw [sub_div] at hl hh
    exact ⟨by dsimp [start]; linarith, by dsimp [start]; linarith⟩
  change ∀ s ∈ Icc (T-ε) (T+ε), ∀ t ∈ Icc (T-ε) (T+ε), s ≤ t → _
  intro s hs t ht hst
  let x : I := ⟨s / L - start, hmem s hs⟩
  let y : I := ⟨t / L - start, hmem t ht⟩
  have hval (a : ℝ) (ha : a ∈ Icc (T-ε) (T+ε)) :
      η.2 ⟨a / L - start, hmem a ha⟩ = periodicTrace β (a / L) := by
    rw [hper]
    congr 1
    change start + (a / L - start) = a / L
    ring
  rw [← hval s hs, ← hval t ht]
  change lengthDistance g (η.2 x) (η.2 y) = t - s
  rcases eq_or_lt_of_le hst with he | hl
  · cases he
    rw [lengthDistance_self, sub_self]
  have hxy : x < y := sub_lt_sub_right (div_lt_div_of_pos_right hl hL) _
  have htime : L * ((y : ℝ) - x) = t - s := by
    change L * ((t / L - start) - (s / L - start)) = _
    field_simp
    ring
  have hdiam (u : I) (hu : u ∈ Icc x y) : lengthDistance g (η.2 x) (η.2 u) ≤ δ := by
    have hdu := arcLength_distance_le g (fun w : I => η.2 w) hu.1
    rw [hconst x u hu.1] at hdu
    have hbound := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL.le (sub_nonneg.mpr hu.1))).1 hdu
    have hle : L * ((u : ℝ) - x) ≤ L * ((y : ℝ) - x) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right (show (u : ℝ) ≤ y from hu.2) _) hL.le
    rw [htime] at hle
    linarith [ht.2, hs.1]
  have heq := (minimizing_subarc g C hC hδ connector hc η
    (hlenη.trans_ne ENNReal.ofReal_ne_top) hminη hxy hdiam).symm.trans (hconst x y hxy.le)
  rw [htime] at heq
  exact (ENNReal.ofReal_eq_ofReal_iff (lengthDistance_nonneg g _ _) (sub_nonneg.mpr hl.le)).1 heq

omit [PreconnectedSpace M] in
/-- The phase recovered from a smooth position germ is the unique phase
whose tangent is the actual velocity. -/
private theorem phase_eq_velocity (C : Connection (tangentBundle S)) (f : ℝ → M)
    {A : Set ℝ} {p : ℝ → Phase S} (hp : IsGeodesicOn S C A p) {t : ℝ}
    (ht : t ∈ A) (heq : (fun s => (p s).1) =ᶠ[𝓝 t] f) :
    p t = (⟨f t, velocity S f t⟩ : Phase S) := by
  have hv := P202.Geometry.MetricGeodesicCompleteness.geodesic_hasVelocityAt C hp ht
  have hv' := P202.Geometry.PiecewiseCurves.HasVelocityAt.congr hv heq
  refine Sigma.ext heq.eq_of_nhds ?_
  exact (cast_heq (congrArg (SmoothManifolds.TangentData.TangentSpace S) heq.eq_of_nhds) (p t).2).symm.trans
    (heq_of_eq (P202.Geometry.PiecewiseCurves.velocity_eq hv').symm)

private theorem lift_local_isometry (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (connector : C(ClosePairs g δ × I, M))
    (hc : IsShortConnector g C δ connector) (hsmall : SmallNeighborhoods g C δ)
    (f : ℝ → M) (hlocal : ∀ T : ℝ, ∃ ε ∈ Ioc 0 δ,
      ∀ s ∈ Icc (T-ε) (T+ε), ∀ t ∈ Icc (T-ε) (T+ε), s ≤ t →
        lengthDistance g (f s) (f t) = t - s) :
    let q := fun t => (⟨f t, velocity S f t⟩ : Phase S)
    IsGeodesicOn S C univ q ∧ ∀ t : ℝ, tangentNorm g (q t).1 (q t).2 = 1 := by
  intro q
  have hlift (T : ℝ) :
      ∃ p : ℝ → Phase S, ∃ A : Set ℝ, T ∈ A ∧
        IsGeodesicOn S C A p ∧ p =ᶠ[𝓝 T] q ∧ tangentNorm g (p T).1 (p T).2 = 1 := by
    obtain ⟨ε, hε, hmetric⟩ := hlocal T
    let a := T - ε
    let B := 2 * ε
    have haB : a + B = T + ε := by dsimp [a, B]; ring
    have hB : 0 < B := by dsimp [B]; linarith [hε.1]
    obtain ⟨J, p, hJ, hp, htrace, hunit⟩ :=
      isometric_arc_geodesic g C hC connector hc hsmall (fun t => f (a + t))
        hB (mul_le_mul_of_nonneg_left hε.2 (by norm_num)) (by
          intro s hs t ht hst
          have hm (u : ℝ) (hu : u ∈ Icc 0 B) : a + u ∈ Icc (T-ε) (T+ε) :=
            ⟨by linarith [hu.1], by linarith [hu.2]⟩
          exact (hmetric (a+s) (hm s hs) (a+t) (hm t ht) (by linarith)).trans (by ring))
    let p' := affineCurve S p 1 (-a)
    let A := affineDomain J.carrier 1 (-a)
    have hp' : IsGeodesicOn S C A p' :=
      C0105.affine_geodesic S C J.carrier p 1 (-a) hp
    have hsubset (t : ℝ) (ht : t ∈ Icc (T-ε) (T+ε)) : t - a ∈ Icc 0 B :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hA (t : ℝ) (ht : t ∈ Icc (T-ε) (T+ε)) : t ∈ A := by
      change 1 * t + -a ∈ J.carrier
      rw [one_mul, ← sub_eq_add_neg]
      exact hJ (hsubset t ht)
    have heq (t : ℝ) (ht : t ∈ Icc (T-ε) (T+ε)) : (p' t).1 = f t := by
      have h := htrace (hsubset t ht)
      change (p (t-a)).1 = f (a + (t-a)) at h
      simpa only [p', affineCurve, one_mul, ← sub_eq_add_neg, add_sub_cancel] using h
    have hT : T ∈ Ioo (T-ε) (T+ε) := ⟨by linarith [hε.1], by linarith [hε.1]⟩
    refine ⟨p', A, hA T (Ioo_subset_Icc_self hT), hp', ?_, ?_⟩
    · filter_upwards [Ioo_mem_nhds hT.1 hT.2] with t ht
      exact phase_eq_velocity C f hp' (hA t (Ioo_subset_Icc_self ht))
        (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun s hs => heq s (Ioo_subset_Icc_self hs))
    · have hpT : p' T = p (T-a) := by simp [p', affineCurve, sub_eq_add_neg]
      rw [hpT]
      exact hunit (T-a) (hsubset T (Ioo_subset_Icc_self hT))
  refine ⟨?_, ?_⟩
  · intro t _
    obtain ⟨p, A, ht, hp, heq, _⟩ := hlift t
    exact P202.Geometry.GaussLemma.geodesicAt_congr C heq (hp t ht)
  · intro t
    obtain ⟨p, A, ht, hp, heq, hu⟩ := hlift t
    rw [← heq.eq_of_nhds]
    exact hu

/-- A class-minimizing short polygon determines a unit-speed periodic geodesic. -/
theorem smooth_conditional : Specs.smoothType.{u} := by
  intro n M _ _ _ S g C hC δ hδ connector hsmall hc k v α hpoly hmin
  dsimp only
  let L := ∑ i, Specs.edgeLength g v i
  intro hL
  change 0 < L at hL
  have hprefix := polygon_prefix_length g C hC hδ connector hc v α hpoly
  have hα : Geo0701.FreeLoops.Specs.length g α = ENNReal.ofReal L := by
    rw [LoopLength.loop_length, unitInterval.univ_eq_Icc, hprefix 1, arclengthTime_one]
  obtain ⟨β, φ, hφ, hφ0, hφ1, hφval, hfac, hlen⟩ :=
    arclength_loop g v α hL (rfl : L = _) hprefix
  have hequiv := LoopClassTransport.freelyHomotopicEquivalence (M := M)
  have hclass : freelyHomotopic α β :=
    hequiv.symm (LoopLength.reparam_homotopic β α φ hφ hφ0 hφ1 hfac)
  have hlenEq := (LoopLength.reparam_length g β α φ hφ hφ0 hφ1 hfac).symm
  have hminβ (η : Loop M) (hη : freelyHomotopic β η) :
      Geo0701.FreeLoops.Specs.length g β ≤ Geo0701.FreeLoops.Specs.length g η := by
    rw [hlenEq]
    exact hmin η (hequiv.trans hclass hη)
  let f (t : ℝ) := periodicTrace β (t / L)
  let ε := min (L / 4) (δ / 4)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεδ : ε ≤ δ := (min_le_right _ _).trans (by linarith)
  have hlocal (T : ℝ) :
      ∀ s ∈ Icc (T-ε) (T+ε), ∀ t ∈ Icc (T-ε) (T+ε), s ≤ t →
        lengthDistance g (f s) (f t) = t - s :=
    arclength_local_isometry g C hC hδ connector hc β hminβ hL hlen T
  let q (t : ℝ) : Phase S := ⟨f t, velocity S f t⟩
  have ⟨hq, hunit⟩ := lift_local_isometry g C hC connector hc hsmall f
    (fun T => ⟨ε, ⟨hε, hεδ⟩, hlocal T⟩)
  change IsGeodesicOn S C univ q at hq
  change ∀ t : ℝ, tangentNorm g (q t).1 (q t).2 = 1 at hunit
  have hperiodF : Function.Periodic f L := by
    intro t
    change periodicTrace β ((t + L) / L) = periodicTrace β (t / L)
    rw [add_div, div_self hL.ne']
    exact periodicTrace_periodic β _
  have hperiod : Function.Periodic q L := by
    intro t
    have hk := C0105.affine_geodesic S C univ q 1 L hq
    have he : (fun s => (affineCurve S q 1 L s).1) = f := by
      funext s
      change f (1 * s + L) = f s
      rw [one_mul, hperiodF s]
    have h := phase_eq_velocity C f hk (show t ∈ affineDomain univ 1 L from trivial)
      (Filter.EventuallyEq.of_eq he)
    have hshift : affineCurve S q 1 L t = q (t + L) := by simp [affineCurve]
    change affineCurve S q 1 L t = q t at h
    rwa [hshift] at h
  have hβtrace (t : I) : β.2 t = (q (L * (t : ℝ))).1 := by
    change β.2 t = periodicTrace β (L * (t : ℝ) / L)
    rw [mul_comm, mul_div_cancel_right₀ _ hL.ne']
    exact (periodicTrace_on_interval β t).symm
  have hαtrace (t : I) : (q (Specs.arclengthTime g v t)).1 = α.2 t := by
    change periodicTrace β (Specs.arclengthTime g v t / L) = α.2 t
    rw [← hφval t, periodicTrace_on_interval β, ← hfac t]
  have hnonconst : ∃ s t : ℝ, (q s).1 ≠ (q t).1 := by
    refine ⟨0, ε / 2, ?_⟩
    intro he
    have hd := hlocal 0 0 ⟨by linarith, by linarith⟩ (ε / 2) ⟨by linarith, by linarith⟩
      (by linarith)
    change f 0 = f (ε / 2) at he
    rw [he, lengthDistance_self] at hd
    linarith
  refine ⟨q, β, ⟨⟨hL, hq, hperiod, hnonconst⟩, hunit⟩, hαtrace, hβtrace,
    hclass, hlenEq, hlenEq.trans hα, ?_, ?_⟩
  · change (∫ t in 0..L, tangentNorm g (q t).1 (q t).2) = L
    simp_rw [hunit]
    simp
  · exact fun T => ⟨ε, hε, fun s hs t ht hst =>
      hlocal T s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht) hst⟩

end Geo0701.SmoothMinimizingPolygon

universe v8_closure_d241e39060bcf174_u0
theorem _root_.«Geo0701».«SmoothMinimizingPolygon».«smooth» : _root_.«Geo0701».«SmoothMinimizingPolygon».«Specs».«smoothType».{v8_closure_d241e39060bcf174_u0} :=
  @_root_.«Geo0701».«SmoothMinimizingPolygon».«smooth_conditional».{v8_closure_d241e39060bcf174_u0}
