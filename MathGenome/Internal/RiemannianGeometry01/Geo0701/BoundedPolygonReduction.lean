import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.BoundedPolygonReduction
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LoopClassTransport
import MathGenome.Internal.RiemannianGeometry01.Geo0701.FreeLoops
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CompleteExponentialMinimizers
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.NormalMinimality
import Mathlib.Topology.EMetricSpace.VariationOnFromTo

import MathGenome.Internal.RiemannianGeometry01.Geo0701.LoopClassTransport
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ShortPolygons
set_option autoImplicit false

namespace Geo0701.BoundedPolygonReduction

open SmoothManifolds.AtlasData SmoothManifolds.ModelData
open P202.MetricData P202.ConnectionData P202.CompleteExponentialData
open _root_.Specs.Geo0701.ShortLoopHomotopy
open Geo0701.ShortPolygons.Specs
open Geo0701.FreeLoops.Specs (Loop freelyHomotopic length)
open Set unitInterval
open scoped ENNReal

universe u

/-- Adding the parameter to cumulative variation makes the change of time
strictly increasing even across constant subarcs. -/
private theorem variationParameter {X : Type u} [MetricSpace X]
    (f : I → X) (hf : Continuous f) (B : ℝ)
    (hB : eVariationOn f univ ≤ ENNReal.ofReal B) (hB₀ : 0 ≤ B) :
    ∃ q : C(I, I), StrictMono q ∧ q 0 = 0 ∧ q 1 = 1 ∧
      ∀ s t : I, s ≤ t → dist (f s) (f t) ≤ (B + 1) * ((q t : ℝ) - q s) := by
  have hbv : BoundedVariationOn f univ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB
  have hlbv := hbv.locallyBoundedVariationOn
  let V : I → ℝ := variationOnFromTo f univ 0
  have hVc : Continuous V := continuous_iff_continuousAt.mpr fun t =>
    (hbv.continuousAt_variationOnFromTo_iff 0 t).mpr hf.continuousAt
  have hVm : Monotone V := fun s t h =>
    variationOnFromTo.monotoneOn hlbv (mem_univ 0) (mem_univ s) (mem_univ t) h
  have hV₀ : V 0 = 0 := variationOnFromTo.self _ _ _
  have hV₁ : V 1 = (eVariationOn f univ).toReal := by
    dsimp only [V]
    rw [variationOnFromTo.eq_of_le _ _ (show (0 : I) ≤ 1 from bot_le),
      show Icc (0 : I) 1 = univ from Icc_bot_top, inter_univ]
  let D : ℝ := V 1 + 1
  have hD : 0 < D := by
    dsimp [D]
    rw [hV₁]
    linarith [ENNReal.toReal_nonneg (a := eVariationOn f univ)]
  have hDB : D ≤ B + 1 := by
    dsimp [D]
    rw [hV₁]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB
    rw [ENNReal.toReal_ofReal hB₀] at h
    exact add_le_add_left h 1
  have hmem (t : I) : (V t + (t : ℝ)) / D ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (add_nonneg ?_ t.2.1) hD.le, (div_le_iff₀ hD).mpr ?_⟩
    · simpa only [hV₀] using hVm (show (0 : I) ≤ t from bot_le)
    · simpa only [one_mul] using add_le_add (hVm (show t ≤ (1 : I) from le_top)) t.2.2
  let q : C(I, I) := ⟨fun t => ⟨_, hmem t⟩,
    ((hVc.add continuous_subtype_val).div_const D).subtype_mk _⟩
  have hqm : StrictMono q := by
    intro s t hst
    exact (div_lt_div_iff_of_pos_right hD).mpr
      (add_lt_add_of_le_of_lt (hVm hst.le) (show (s : ℝ) < (t : ℝ) from hst))
  refine ⟨q, hqm, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change (V 0 + 0) / D = 0
    rw [hV₀, add_zero, zero_div]
  · apply Subtype.ext
    change D / D = 1
    exact div_self hD.ne'
  intro s t hst
  have hdist : dist (f s) (f t) ≤ V t - V s := by
    change dist (f s) (f t) ≤ variationOnFromTo f univ 0 t - variationOnFromTo f univ 0 s
    rw [variationOnFromTo.sub_right hlbv (mem_univ 0) (mem_univ t) (mem_univ s),
      variationOnFromTo.eq_of_le _ _ hst, dist_edist]
    exact ENNReal.toReal_mono (hlbv s t (mem_univ s) (mem_univ t))
      (eVariationOn.edist_le f ⟨mem_univ _, le_rfl, hst⟩ ⟨mem_univ _, hst, le_rfl⟩)
  have hdiff : D * ((q t : ℝ) - q s) = V t - V s + ((t : ℝ) - s) := by
    change D * ((V t + (t : ℝ)) / D - (V s + (s : ℝ)) / D) = _
    field_simp
    ring
  calc
    dist (f s) (f t) ≤ D * ((q t : ℝ) - q s) := by
      rw [hdiff]
      exact hdist.trans (le_add_of_nonneg_right (sub_nonneg.mpr hst))
    _ ≤ _ := mul_le_mul_of_nonneg_right hDB (sub_nonneg.mpr (hqm.monotone hst))

private theorem node_mem {k : ℕ} (j : Fin (k + 2)) : node j ∈ Icc (0 : ℝ) 1 := by
  have hN : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  exact ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_le_one hN).mpr
    (by exact_mod_cast Nat.le_of_lt_succ j.isLt)⟩

private theorem node_monotone {k : ℕ} : Monotone (@node k) := by
  intro i j hij
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast hij

private theorem node_zero {k : ℕ} : node (0 : Fin (k + 2)) = 0 := by
  simp [node]

private theorem node_last {k : ℕ} : node (Fin.last (k + 1)) = 1 := by
  simpa [node] using (div_self (show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity))

private theorem node_gap {k : ℕ} (i : Fin (k + 1)) :
    node i.succ - node i.castSucc = 1 / ((k + 1 : ℕ) : ℝ) := by
  simp only [node, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, ← sub_div]
  ring

private theorem exists_node_interval {k : ℕ} (t : I) :
    ∃ i : Fin (k + 1), (t : ℝ) ∈ Icc (node i.castSucc) (node i.succ) := by
  let N : ℝ := (k + 1 : ℕ)
  let x : ℝ := N * (t : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hx : 0 ≤ x := mul_nonneg hN.le t.2.1
  have hxN : x ≤ N := mul_le_of_le_one_right hN.le t.2.2
  let i : Fin (k + 1) := ⟨min ⌊x⌋₊ k, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hi : (i.val : ℝ) ≤ x :=
    (Nat.cast_le.mpr (min_le_left ⌊x⌋₊ k)).trans (Nat.floor_le hx)
  have hj : x ≤ ((i.val + 1 : ℕ) : ℝ) := by
    rcases le_total ⌊x⌋₊ k with h | h
    · change x ≤ ((min ⌊x⌋₊ k + 1 : ℕ) : ℝ)
      rw [min_eq_left h]
      exact (Nat.lt_of_floor_lt (Nat.lt_succ_self _)).le
    · change x ≤ ((min ⌊x⌋₊ k + 1 : ℕ) : ℝ)
      rw [min_eq_right h]
      exact hxN
  exact ⟨i, (div_le_iff₀ hN).mpr (by simpa [x, mul_comm] using hi),
    (le_div_iff₀ hN).mpr (by simpa [x, mul_comm] using hj)⟩

private theorem cyclic_node_value {X : Type u} [TopologicalSpace X] (α : Loop X)
    {k : ℕ} (p : Fin (k + 2) → I) (h₀ : p 0 = 0)
    (h₁ : p (Fin.last (k + 1)) = 1) (j : Fin (k + 2)) :
    α.2 (p (cyclicIndex j).castSucc) = α.2 (p j) := by
  by_cases h : j.val < k + 1
  · congr 2
    apply Fin.ext
    exact Nat.mod_eq_of_lt h
  · have hj : j = Fin.last (k + 1) := Fin.ext (by
      change j.val = k + 1
      have := j.isLt
      omega)
    subst j
    have hi : (cyclicIndex (Fin.last (k + 1))).castSucc = (0 : Fin (k + 2)) := by
      apply Fin.ext
      exact Nat.mod_self _
    rw [hi, h₀, h₁, α.2.source, α.2.target]

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem connector_dist_from_source (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) {δ : ℝ}
    (connector : C(ClosePairs g δ × I, M)) (hc : IsShortConnector g C δ connector)
    (z : ClosePairs g δ) (t : I) :
    lengthDistance g z.val.1 (connector (z, t)) ≤ lengthDistance g z.val.1 z.val.2 := by
  open P202.Geometry in
  obtain ⟨γ, _, _, hmin, _, _, hγ⟩ := hc.realizes z
  have hprefix := CompleteExponentialMinimizers.lengthDistance_le_length g
    (PiecewiseCurves.restrict γ 0 t le_rfl t.2.1 t.2.2)
  change lengthDistance g (γ 0) (γ t) ≤ _ at hprefix
  rw [hmin.1] at hprefix
  rw [(hγ t).1]
  exact hprefix.trans ((NormalMinimality.length_restrict_le g γ le_rfl t.2.1 t.2.2).trans
    (show P202.CurveData.length g γ = lengthDistance g z.val.1 z.val.2 from hmin.2.2.2).le)

private theorem close_freelyHomotopic (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) {δ : ℝ}
    (connector : C(ClosePairs g δ × I, M)) (hc : IsShortConnector g C δ connector)
    (α β : Loop M) (h : ∀ t : I, lengthDistance g (α.2 t) (β.2 t) ≤ 2 * δ) :
    freelyHomotopic α β := by
  let z : C(I, ClosePairs g δ) :=
    ⟨fun t => ⟨(α.2 t, β.2 t), h t⟩,
      (α.2.continuous.prodMk β.2.continuous).subtype_mk _⟩
  let H : C(I × I, M) := connector.comp ⟨fun p => (z p.2, p.1),
    (z.continuous.comp continuous_snd).prodMk continuous_fst⟩
  refine ⟨H, fun t => hc.source (z t), fun t => hc.target (z t), ?_⟩
  intro s
  change connector (z 0, s) = connector (z 1, s)
  have hz : z 0 = z 1 := by
    apply Subtype.ext
    change (α.2 0, β.2 0) = (α.2 1, β.2 1)
    rw [α.2.source, α.2.target, β.2.source, β.2.target]
  rw [hz]

private theorem reparam_freelyHomotopic (α β : Loop M) (q : C(I, I))
    (h₀ : q 0 = 0) (h₁ : q 1 = 1) (h : ∀ t : I, α.2 t = β.2 (q t)) :
    freelyHomotopic α β := by
  let H : C(I × I, M) :=
    ⟨fun p => β.2 (Icc.convexComb (q p.2) p.2 p.1),
      β.2.continuous.comp (Icc.continuous_convexComb_prod.comp
        ((q.continuous.comp continuous_snd).prodMk (continuous_snd.prodMk continuous_fst)))⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro t
    change β.2 (Icc.convexComb (q t) t 0) = _
    rw [Icc.convexComb_zero, h]
  · intro t
    change β.2 (Icc.convexComb (q t) t 1) = _
    rw [Icc.convexComb_one]
  · intro s
    change β.2 (Icc.convexComb (q 0) 0 s) = β.2 (Icc.convexComb (q 1) 1 s)
    rw [h₀, h₁, Icc.convexComb_eq, Icc.convexComb_eq, β.2.source, β.2.target]

/-- Bounded-length loops admit a polygon with one subdivision count for the
whole length class. -/
theorem reduce_conditional
    (join : Geo0701.ShortPolygons.Specs.joinType.{u})
    (homotopyEquivalence : Geo0701.LoopClassTransport.Specs.freelyHomotopicEquivalenceType.{u}) :
    Specs.reduceType.{u} := by
  classical
  intro n M _ _ _ S g C δ hδ connector _ hc B hB
  obtain ⟨k, hk⟩ := exists_nat_gt ((B + 1) / δ)
  have hN : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hmesh : (B + 1) * (1 / ((k + 1 : ℕ) : ℝ)) ≤ δ := by
    rw [mul_one_div, div_le_iff₀ hN]
    have hk' := (div_lt_iff₀ hδ).mp hk
    have hcast : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    exact hk'.le.trans (by simpa only [mul_comm δ] using mul_le_mul_of_nonneg_right hcast hδ.le)
  obtain ⟨F, hF⟩ := join g C hδ connector hc k
  refine ⟨k, ?_⟩
  intro α hα
  obtain ⟨d, htop, hd⟩ := P202.Geometry.CompleteExponentialMinimizers.lengthDistance_metric g
  let f : I → M := fun t => α.2 t
  have hf : @Continuous I M _ d.toUniformSpace.toTopologicalSpace f := by
    rw [htop]
    exact α.2.continuous
  have hv := Geo0701.FreeLoops.length_eq_eVariationOn g α d hd
  obtain ⟨q, hqm, hq₀, hq₁, hq⟩ := @variationParameter M d f hf B (hv ▸ hα) hB.le
  have hqdist (s t : I) (hst : s ≤ t) :
      lengthDistance g (α.2 s) (α.2 t) ≤ (B + 1) * ((q t : ℝ) - q s) := by
    rw [← hd]
    exact hq s t hst
  have hcover : Icc (0 : ℝ) 1 ⊆ range (fun t : I => (q t : ℝ)) :=
    (isPreconnected_range (continuous_subtype_val.comp q.continuous)).Icc_subset
      ⟨0, congrArg Subtype.val hq₀⟩ ⟨1, congrArg Subtype.val hq₁⟩
  choose p hp using fun j : Fin (k + 2) => hcover (node_mem j)
  change ∀ j, (q (p j) : ℝ) = node j at hp
  have hp₀ : p 0 = 0 := hqm.injective (Subtype.ext ((hp 0).trans (node_zero.trans
    (congrArg Subtype.val hq₀).symm)))
  have hp₁ : p (Fin.last (k + 1)) = 1 := hqm.injective (Subtype.ext
    ((hp _).trans (node_last.trans (congrArg Subtype.val hq₁).symm)))
  have hpm : Monotone p := fun i j hij =>
    hqm.le_iff_le.mp (show (q (p i) : ℝ) ≤ q (p j) by
      rw [hp i, hp j]
      exact node_monotone hij)
  let vertices : Fin (k + 1) → M := fun i => α.2 (p i.castSucc)
  have hver (j : Fin (k + 2)) : vertices (cyclicIndex j) = α.2 (p j) :=
    cyclic_node_value α p hp₀ hp₁ j
  have hedge (i : Fin (k + 1)) :
      lengthDistance g (α.2 (p i.castSucc)) (α.2 (p i.succ)) ≤ δ := by
    apply (hqdist _ _ (hpm (Fin.castSucc_le_succ i))).trans
    rw [hp i.succ, hp i.castSucc, node_gap]
    exact hmesh
  let v : ShortTuples g δ k := ⟨vertices, fun i => by
    rw [hver i.castSucc, hver i.succ]
    exact hedge i⟩
  obtain ⟨hpoly, β, _, hFβ, _, hlen, _⟩ := hF v
  have hpolyβ : IsPolygon g hδ connector v (fun t => β.2 t) := by
    intro i t ht
    exact ((hFβ t).1).trans (hpoly i t ht)
  refine ⟨v, β, hpolyβ, ?_, ?_⟩
  · let βq : Loop M := ⟨β.1, {
      toContinuousMap := β.2.toContinuousMap.comp q
      source' := by change β.2 (q 0) = β.1; rw [hq₀, β.2.source]
      target' := by change β.2 (q 1) = β.1; rw [hq₁, β.2.target] }⟩
    have hclose (t : I) : lengthDistance g (α.2 t) (βq.2 t) ≤ 2 * δ := by
      obtain ⟨i, hi⟩ := exists_node_interval (k := k) (q t)
      have hpt : p i.castSucc ≤ t := hqm.le_iff_le.mp
        (show (q (p i.castSucc) : ℝ) ≤ q t by rw [hp]; exact hi.1)
      have htδ : lengthDistance g (α.2 (p i.castSucc)) (α.2 t) ≤ δ := by
        apply (hqdist _ _ hpt).trans
        rw [hp]
        apply le_trans _ hmesh
        rw [← node_gap i]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right hi.2 _) (by positivity)
      have hβδ : lengthDistance g (α.2 (p i.castSucc)) (βq.2 t) ≤ δ := by
        change lengthDistance g (α.2 (p i.castSucc)) (β.2 (q t)) ≤ δ
        have heq : β.2 (q t) = connector (edgePair g hδ v i, edgeTime i (q t)) :=
          hpolyβ i (q t) hi
        rw [heq, ← hver i.castSucc]
        exact (connector_dist_from_source g C connector hc (edgePair g hδ v i)
          (edgeTime i (q t))).trans (v.property i)
      calc
        lengthDistance g (α.2 t) (βq.2 t) ≤
            lengthDistance g (α.2 t) (α.2 (p i.castSucc)) +
              lengthDistance g (α.2 (p i.castSucc)) (βq.2 t) :=
          P202.Geometry.CompleteExponentialMinimizers.lengthDistance_triangle g _ _ _
        _ ≤ 2 * δ := by
          rw [P202.Geometry.CompleteExponentialMinimizers.lengthDistance_comm g (α.2 t)
            (α.2 (p i.castSucc)), two_mul]
          exact add_le_add htδ hβδ
    exact homotopyEquivalence.trans (close_freelyHomotopic g C connector hc α βq hclose)
      (reparam_freelyHomotopic βq β q hq₀ hq₁ (fun _ => rfl))
  · let time : ℕ → I := fun j => p ⟨min j (k + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩
    have htime : Monotone time := fun i j hij =>
      hpm (min_le_min_right _ hij)
    have hsum : (∑ i ∈ Finset.range (k + 1),
        ENNReal.ofReal (lengthDistance g (α.2 (time (i + 1))) (α.2 (time i)))) ≤ length g α :=
      le_iSup (fun part : ℕ × {t : ℕ → I // Monotone t} =>
        ∑ i ∈ Finset.range part.1,
          ENNReal.ofReal (lengthDistance g (α.2 (part.2.1 (i + 1))) (α.2 (part.2.1 i))))
        (k + 1, ⟨time, htime⟩)
    rw [← Fin.sum_univ_eq_sum_range] at hsum
    rw [hlen]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hsum
    change ENNReal.ofReal (lengthDistance g (vertices (cyclicIndex i.castSucc))
      (vertices (cyclicIndex i.succ))) = _
    rw [hver i.castSucc, hver i.succ, P202.Geometry.CompleteExponentialMinimizers.lengthDistance_comm]
    have hi : i.val ≤ k + 1 := i.isLt.le
    have hj : i.val + 1 ≤ k + 1 := i.isLt
    simp only [time, min_eq_left hi, min_eq_left hj]
    rfl

end Geo0701.BoundedPolygonReduction

universe v8_closure_b2ff18eeab896ed3_u0
theorem _root_.«Geo0701».«BoundedPolygonReduction».«reduce» : _root_.«Geo0701».«BoundedPolygonReduction».«Specs».«reduceType».{v8_closure_b2ff18eeab896ed3_u0} :=
  @_root_.«Geo0701».«BoundedPolygonReduction».«reduce_conditional».{v8_closure_b2ff18eeab896ed3_u0} (@_root_.«Geo0701».«ShortPolygons».«join».{v8_closure_b2ff18eeab896ed3_u0}) (@_root_.«Geo0701».«LoopClassTransport».«freelyHomotopicEquivalence».{v8_closure_b2ff18eeab896ed3_u0})
