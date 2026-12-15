import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLiftDistance
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSmallBalls
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.PathOps
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLiftLocal
import Mathlib.Topology.Connected.TotallyDisconnected

/-! The projected-length metric on a topological cover. -/

open Set Bundle unitInterval
open scoped ENNReal Topology

namespace Geo05

open Specs.Geo05.KLiftLocal (sheet)

variable {E Y F : Type*} [TopologicalSpace E] [MetricSpace Y] [TopologicalSpace F]
  {p : E → Y}

private theorem liftedDistance_eq_iInf_map (hp : Continuous p) (a b : E) :
    liftedDistance p a b = ⨅ c : Path a b, pathLength (c.map hp) := by
  simp only [liftedDistance_eq_iInf_path, pathLength_map]

private theorem liftedDistance_le_pathLength (hp : Continuous p) {a b : E} (c : Path a b) :
    liftedDistance p a b ≤ pathLength (c.map hp) := by
  rw [liftedDistance_eq_iInf_map hp]
  exact iInf_le _ c

theorem liftedDistance_self (hp : Continuous p) (a : E) : liftedDistance p a a = 0 := by
  apply le_antisymm _ zero_le
  refine (liftedDistance_le_pathLength hp (Path.refl a)).trans_eq ?_
  rw [pathLength_map, curveLength, eVariationOn.eq_zero_iff]
  intro x hx y hy
  simp only [Function.comp_apply, Path.extend_apply _ hx, Path.extend_apply _ hy,
    Path.refl_apply, edist_self]

theorem liftedDistance_comm (hp : Continuous p) (a b : E) :
    liftedDistance p a b = liftedDistance p b a := by
  have h (x y : E) : liftedDistance p x y ≤ liftedDistance p y x := by
    rw [liftedDistance_eq_iInf_map hp y x]
    refine le_iInf fun c => (liftedDistance_le_pathLength hp c.symm).trans_eq ?_
    rw [← Path.map_symm, pathLength_symm]
  exact (h a b).antisymm (h b a)

theorem liftedDistance_triangle (hp : Continuous p) (a b c : E) :
    liftedDistance p a c ≤ liftedDistance p a b + liftedDistance p b c := by
  rw [liftedDistance_eq_iInf_map hp a b, liftedDistance_eq_iInf_map hp b c]
  refine ENNReal.le_iInf_add_iInf fun f g => (liftedDistance_le_pathLength hp (f.trans g)).trans_eq ?_
  rw [Path.map_trans, pathLength_trans]

theorem edist_le_liftedDistance (p : E → Y) (a b : E) :
    edist (p a) (p b) ≤ liftedDistance p a b := by
  rw [liftedDistance_eq_iInf_path]
  refine le_iInf fun c => ?_
  simpa only [Function.comp_apply, Path.extend_zero, Path.extend_one] using
    edist_le_curveLength (p ∘ c.extend) (a := 0) (b := 1) zero_le_one

theorem liftedDistanceLaws : Specs.Geo05.KLiftLocal.LiftedDistanceLaws := by
  intro E Y _ _ p hp
  exact ⟨liftedDistance_self hp, liftedDistance_comm hp, liftedDistance_triangle hp,
    edist_le_liftedDistance p⟩

theorem liftedBallCharts : Specs.Geo05.KLiftLocal.LiftedBallCharts := by
  intro E Y _ _ p hp hs hY hcat y
  have h := hp y
  have : Nonempty (p ⁻¹' {y}) := by
    obtain ⟨a, ha⟩ := hs y
    exact ⟨⟨a, ha⟩⟩
  let t := h.toTrivialization
  have hy : y ∈ t.baseSet := h.mem_toTrivialization_baseSet
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp t.open_baseSet y hy
  obtain ⟨R, hR, hballs⟩ := hasConvexCATZeroBalls_of_locallyCATZero hY hcat y
  refine ⟨h.1, t, min R δ, lt_min hR hδ, fun r hr hlt => ?_⟩
  exact ⟨(Metric.ball_subset_ball (lt_min_iff.mp hlt).2.le).trans hsub,
    hballs r hr (lt_min_iff.mp hlt).1⟩

private theorem isOpen_sheet [DiscreteTopology F] (hp : Continuous p)
    (t : Trivialization F p) {U : Set Y} (hU : IsOpen U)
    (hsub : U ⊆ t.baseSet) (i : F) : IsOpen (sheet t U i) := by
  have h : IsOpen (t.source ∩ (Prod.snd ∘ t) ⁻¹' {i}) :=
    t.continuousOn_toFun.snd.isOpen_inter_preimage t.open_source (isOpen_discrete _)
  convert (hU.preimage hp).inter h using 1
  ext a
  change (p a ∈ U ∧ (t a).2 = i) ↔
    p a ∈ U ∧ (a ∈ t.source ∧ (t a).2 = i)
  exact ⟨fun ha => ⟨ha.1, t.mem_source.mpr (hsub ha.1), ha.2⟩,
    fun ha => ⟨ha.1, ha.2.2⟩⟩

theorem liftedDistanceOnSheet : Specs.Geo05.KLiftLocal.LiftedDistanceOnSheet := by
  intro E Y F _ _ _ p hp t y R hsub hcat i a b ha hb
  apply le_antisymm _ (edist_le_liftedDistance p a b)
  let A : Metric.ball y R := ⟨p a, ha.1⟩
  let B : Metric.ball y R := ⟨p b, hb.1⟩
  obtain ⟨s⟩ := hcat.1 A B (by simp [Specs.Geo05.KModels.DValue])
  let f : Metric.ball y R → E := fun u => t.toOpenPartialHomeomorph.symm (u, i)
  have hf : Continuous f :=
    t.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      (continuous_subtype_val.prodMk continuous_const)
      (fun u => t.mem_target.mpr (hsub u.property))
  have hfa : f A = a := by
    change t.toOpenPartialHomeomorph.symm (p a, i) = a
    rw [← ha.2]
    exact t.symm_apply_mk_proj (t.mem_source.mpr (hsub ha.1))
  have hfb : f B = b := by
    change t.toOpenPartialHomeomorph.symm (p b, i) = b
    rw [← hb.2]
    exact t.symm_apply_mk_proj (t.mem_source.mpr (hsub hb.1))
  let c : Path a b := (s.val.map hf).cast hfa.symm hfb.symm
  refine (liftedDistance_le_pathLength hp c).trans_eq ?_
  have heq : c.map hp =
      (s.val.map (continuous_subtype_val : Continuous (Subtype.val : Metric.ball y R → Y))) := by
    ext u
    change p (f (s.val u)) = (s.val u).val
    exact t.proj_symm_apply' (hsub (s.val u).property)
  rw [heq, pathLength_map, curveLength_comp_isometry _ (show Isometry (Subtype.val : Metric.ball y R → Y) from fun _ _ => rfl)]
  exact curveLength_geodesicSegment s

theorem liftedDistanceToSheetComplement :
    Specs.Geo05.KLiftLocal.LiftedDistanceToSheetComplement := by
  intro E Y F _ _ _ _ p t y R hsub i a b ha hb
  rw [show Specs.Geo05.KLiftDistance.liftedDistanceValue p a b = liftedDistance p a b from rfl,
    liftedDistance_eq_iInf_path]
  refine le_iInf fun c => ?_
  by_contra! hshort
  have hstay (u : I) : p (c u) ∈ Metric.ball y R := by
    have hlen : edist (p a) (p (c u)) ≤ curveLength (p ∘ c.extend) 0 1 := by
      calc
        _ ≤ curveLength (p ∘ c.extend) 0 u := by
          simpa only [Function.comp_apply, Path.extend_zero, Path.extend_extends'] using
            edist_le_curveLength (p ∘ c.extend) u.property.1
        _ ≤ _ := eVariationOn.mono _ (Icc_subset_Icc_right u.property.2)
    have hd : dist (p a) (p (c u)) < R - dist (p a) y := by
      have hh : ENNReal.ofReal (dist (p a) (p (c u))) <
          ENNReal.ofReal (R - dist (p a) y) := by
        rw [← edist_dist]
        exact hlen.trans_lt hshort
      exact lt_of_not_ge fun h => hh.not_ge (ENNReal.ofReal_le_ofReal h)
    rw [Metric.mem_ball]
    have ht := dist_triangle (p (c u)) (p a) y
    rw [dist_comm (p (c u)) (p a)] at ht
    linarith
  have hcont : Continuous (fun u : I => (t (c u)).2) :=
    t.continuousOn_toFun.snd.comp_continuous c.continuous
      (fun u => t.mem_source.mpr (hsub (hstay u)))
  have hc : (t (c 1)).2 = (t (c 0)).2 :=
    PreconnectedSpace.constant inferInstance hcont
  rw [c.source, c.target] at hc
  exact hb ⟨by simpa only [c.target] using hstay 1, hc.trans ha.2⟩

private theorem liftedDistance_finite [PreconnectedSpace E] (hp : IsCoveringMap p)
    (hs : Function.Surjective p) (hY : LengthSpace Y) (hcat : LocallyCATZero Y)
    (a b : E) : liftedDistance p a b < ⊤ := by
  let S : Set E := {x | liftedDistance p a x < ⊤}
  have localFinite (x : E) : ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∀ z ∈ U, liftedDistance p x z < ⊤ := by
    obtain ⟨hdisc, t, R, hR, ht⟩ := liftedBallCharts p hp hs hY hcat (p x)
    let _ := hdisc
    obtain ⟨hsub, hball, _⟩ := ht (R / 2) (by linarith) (by linarith)
    have hx : x ∈ sheet t (Metric.ball (p x) (R / 2)) (t x).2 :=
      ⟨Metric.mem_ball_self (by linarith), rfl⟩
    refine ⟨_, isOpen_sheet hp.continuous t Metric.isOpen_ball hsub _, hx, fun z hz => ?_⟩
    change Specs.Geo05.KLiftDistance.liftedDistanceValue p x z < ⊤
    rw [liftedDistanceOnSheet hp.continuous t (p x) (R / 2) hsub hball _ x z hx hz]
    exact edist_lt_top _ _
  have htrans {x y z : E} (hxy : liftedDistance p x y < ⊤)
      (hyz : liftedDistance p y z < ⊤) : liftedDistance p x z < ⊤ :=
    (liftedDistance_triangle hp.continuous x y z).trans_lt (ENNReal.add_lt_top.mpr ⟨hxy, hyz⟩)
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hU, hxU, hfin⟩ := localFinite x
    exact Filter.mem_of_superset (hU.mem_nhds hxU) fun z hz => htrans hx (hfin z hz)
  have hclosed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hU, hxU, hfin⟩ := localFinite x
    refine Filter.mem_of_superset (hU.mem_nhds hxU) fun z hz hzS => hx (htrans hzS ?_)
    exact (liftedDistance_comm hp.continuous z x).symm ▸ hfin z hz
  have hS : S = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩
    ⟨a, by change liftedDistance p a a < ⊤; simp [liftedDistance_self hp.continuous]⟩
  show b ∈ S
  rw [hS]
  trivial

private theorem mem_centered_sheet_iff [DiscreteTopology F] (hp : Continuous p)
    (t : Trivialization F p) (a b : E) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball (p a) r ⊆ t.baseSet) (hcat : ComparisonSpec.cat 0 (Metric.ball (p a) r))
    (hfin : liftedDistance p a b < ⊤) :
    b ∈ sheet t (Metric.ball (p a) r) (t a).2 ↔ (liftedDistance p a b).toReal < r := by
  have ha : a ∈ sheet t (Metric.ball (p a) r) (t a).2 := ⟨Metric.mem_ball_self hr, rfl⟩
  have hiff : (liftedDistance p a b).toReal < r ↔ liftedDistance p a b < ENNReal.ofReal r := by
    rw [← ENNReal.toReal_lt_toReal hfin.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le]
  rw [hiff]
  constructor
  · intro hb
    change Specs.Geo05.KLiftDistance.liftedDistanceValue p a b < ENNReal.ofReal r
    rw [liftedDistanceOnSheet hp t (p a) r hsub hcat _ a b ha hb, edist_comm, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (Metric.mem_ball.mp hb.1)
  · intro hb
    by_contra hn
    have hh := liftedDistanceToSheetComplement t (p a) r hsub _ a b ha hn
    rw [dist_self, sub_zero] at hh
    exact hb.not_ge hh

theorem liftedMetric : Specs.Geo05.KLiftLocal.LiftedMetric := by
  intro E Y τ _ _ p hp hs hY hcat
  have hfin := liftedDistance_finite hp hs hY hcat
  refine ⟨hfin, ?_⟩
  let d : E → E → ℝ := fun a b => (liftedDistance p a b).toReal
  have hself (a : E) : d a a = 0 := by simp [d, liftedDistance_self hp.continuous]
  have hcomm (a b : E) : d a b = d b a :=
    congrArg ENNReal.toReal (liftedDistance_comm hp.continuous a b)
  have htri (a b c : E) : d a c ≤ d a b + d b c := by
    change (liftedDistance p a c).toReal ≤
      (liftedDistance p a b).toReal + (liftedDistance p b c).toReal
    rw [← ENNReal.toReal_add (hfin a b).ne (hfin b c).ne]
    exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hfin a b, hfin b c⟩).ne
      (liftedDistance_triangle hp.continuous a b c)
  have ht (U : Set E) : IsOpen U ↔ ∀ a ∈ U, ∃ r > 0, ∀ b, d a b < r → b ∈ U := by
    rw [isOpen_iff_mem_nhds]
    refine forall₂_congr fun a ha => ?_
    obtain ⟨hdisc, t, R, hR, ht⟩ := liftedBallCharts p hp hs hY hcat (p a)
    let _ := hdisc
    have hbase : p a ∈ t.baseSet := by
      exact (ht (R / 2) (by linarith) (by linarith)).1 (Metric.mem_ball_self (by linarith))
    have hi : t.toOpenPartialHomeomorph.symm (p a, (t a).2) = a :=
      t.symm_apply_mk_proj (t.mem_source.mpr hbase)
    constructor
    · intro hU
      have hc : ContinuousAt (fun y => t.toOpenPartialHomeomorph.symm (y, (t a).2)) (p a) :=
        t.continuousAt_symm_prodMk_left hbase
      have hpre := hc (show U ∈ 𝓝 (t.toOpenPartialHomeomorph.symm (p a, (t a).2)) by rwa [hi])
      obtain ⟨ε, hε, hsmall⟩ := Metric.mem_nhds_iff.mp hpre
      let r := min ε (R / 2)
      have hr : 0 < r := lt_min hε (by linarith)
      obtain ⟨hsub, hcat', _⟩ := ht r hr ((min_le_right _ _).trans_lt (by linarith))
      refine ⟨r, hr, fun b hb => ?_⟩
      have hb' := (mem_centered_sheet_iff hp.continuous t a b hr hsub hcat' (hfin a b)).mpr hb
      have hbeq : t.toOpenPartialHomeomorph.symm (p b, (t a).2) = b := by
        rw [← hb'.2]
        exact t.symm_apply_mk_proj (t.mem_source.mpr (hsub hb'.1))
      have hm := hsmall (Metric.ball_subset_ball (min_le_left ε (R / 2)) hb'.1)
      rwa [mem_preimage, hbeq] at hm
    · rintro ⟨ε, hε, hU⟩
      let r := min ε (R / 2)
      have hr : 0 < r := lt_min hε (by linarith)
      obtain ⟨hsub, hcat', _⟩ := ht r hr ((min_le_right _ _).trans_lt (by linarith))
      have hopen := isOpen_sheet hp.continuous t Metric.isOpen_ball hsub (t a).2
      exact Filter.mem_of_superset (hopen.mem_nhds ⟨Metric.mem_ball_self hr, rfl⟩) fun b hb =>
        hU b (((mem_centered_sheet_iff hp.continuous t a b hr hsub hcat' (hfin a b)).mp hb).trans_le
          (min_le_left ε (R / 2)))
  have hsep (a b : E) (hab : d a b = 0) : a = b := by
    obtain ⟨hdisc, t, R, hR, ht⟩ := liftedBallCharts p hp hs hY hcat (p a)
    let _ := hdisc
    have hr : 0 < R / 2 := by linarith
    obtain ⟨hsub, hcat', _⟩ := ht (R / 2) hr (by linarith)
    have hb := (mem_centered_sheet_iff hp.continuous t a b hr hsub hcat' (hfin a b)).mpr
      (show d a b < R / 2 by rwa [hab])
    have hpa : p a = p b := by
      apply edist_eq_zero.mp
      apply le_antisymm _ bot_le
      apply (edist_le_liftedDistance p a b).trans
      exact ((ENNReal.toReal_eq_zero_iff _).mp hab).resolve_right (hfin a b).ne |>.le
    have ha := t.symm_apply_mk_proj (t.mem_source.mpr (hsub (Metric.mem_ball_self hr)))
    have hb' := t.symm_apply_mk_proj (t.mem_source.mpr (hsub hb.1))
    calc
      a = t.toOpenPartialHomeomorph.symm (p a, (t a).2) := ha.symm
      _ = t.toOpenPartialHomeomorph.symm (p b, (t b).2) :=
        congrArg (fun v : Y × (p ⁻¹' {p a}) => t.toOpenPartialHomeomorph.symm v)
          (Prod.ext hpa hb.2.symm)
      _ = b := hb'
  let m := MetricSpace.ofDistTopology d hself hcomm htri ht hsep
  refine ⟨m, rfl, fun a b => ?_⟩
  have heq := @edist_dist E m.toPseudoMetricSpace a b
  exact heq.trans (ENNReal.ofReal_toReal (hfin a b).ne)

end Geo05
