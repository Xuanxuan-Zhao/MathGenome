import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MTrapped
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MEndpointInjective
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MNonradial
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws
import Mathlib.Topology.MetricSpace.Sequences

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MEndpointInjective
open Filter Function MeasureTheory Set
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.MEndpoint (endpointLimitSet)

private theorem endpointLimitSet_norm_ge {lam : ℂ} {c : ℝ} {w : ℂ}
    (hw : w ∈ endpointLimitSet lam c) : c ≤ ‖w‖ := by
  obtain ⟨z, n, _, hliminf, _, hw⟩ := hw
  by_contra! h
  obtain ⟨r, hrw, hrc⟩ := exists_between h
  have he : ∀ᶠ k in atTop, ‖(f lam)^[n k] (z k)‖ < r :=
    hw.norm.eventually (gt_mem_nhds hrw)
  have hmin (k : ℕ) :
      (Finset.Iic (n k)).inf' Finset.nonempty_Iic (fun j => ‖(f lam)^[j] (z k)‖)
          ≤ ‖(f lam)^[n k] (z k)‖ :=
    Finset.inf'_le _ (Finset.mem_Iic.mpr le_rfl)
  have hlow (k : ℕ) : 0 ≤
      (Finset.Iic (n k)).inf' Finset.nonempty_Iic (fun j => ‖(f lam)^[j] (z k)‖) :=
    Finset.le_inf' _ _ (fun _ _ => norm_nonneg _)
  have hle : liminf (fun k => (Finset.Iic (n k)).inf'
      Finset.nonempty_Iic (fun j => ‖(f lam)^[j] (z k)‖)) atTop ≤ r :=
    liminf_le_of_frequently_le
      (he.frequently.mono fun k hk => (hmin k).trans hk.le) (isBoundedUnder_of ⟨0, hlow⟩)
  exact (hliminf.trans hle).not_gt hrc

private theorem positive_orbit_lower_bound {u : ℕ → ℂ} (hne : ∀ j, u j ≠ 0)
    (h : ¬ MapClusterPt (0 : ℂ) atTop u) :
    ∃ r : ℝ, 0 < r ∧ ∀ j, r ≤ ‖u j‖ := by
  classical
  have ht : ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop, r ≤ ‖u j‖ := by
    by_contra! htail
    apply h
    apply (Metric.nhds_basis_ball.mapClusterPt_iff_frequently).mpr
    intro r hr
    simpa only [Metric.mem_ball, dist_zero_right, not_not] using
      (not_eventually.mp (htail r hr))
  obtain ⟨r, hr, ht⟩ := ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp ht
  let a := (Finset.Iic N).inf' Finset.nonempty_Iic (fun j => ‖u j‖)
  have ha : 0 < a :=
    (Finset.lt_inf'_iff _).mpr fun j _ => norm_pos_iff.mpr (hne j)
  refine ⟨min r a, lt_min hr ha, fun j => ?_⟩
  by_cases hj : N ≤ j
  · exact (min_le_left _ _).trans (hN j hj)
  · exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_Iic.mpr (by omega)))

private theorem orbit_cluster_mem_endpointLimitSet {lam x : ℂ} {c : ℝ}
    (hj : x ∈ J lam) (hrad : ¬ Specs.YeChenExp.MNonradial.IsRadial lam x)
    (hc : ∀ j : ℕ, c ≤ ‖(f lam)^[j] x‖) {w : ℂ}
    (hw : MapClusterPt w atTop (fun j : ℕ => (f lam)^[j] x)) :
    w ∈ endpointLimitSet lam c := by
  obtain ⟨n, hn, hlim⟩ := hw.tendsto_subseq
  have ht := hn.tendsto_atTop
  refine ⟨fun _ => x, n, ht, ?_, ?_, hlim⟩
  · have hbelow (k : ℕ) :
        c ≤ (Finset.Iic (n k)).inf' Finset.nonempty_Iic (fun j => ‖(f lam)^[j] x‖) :=
      Finset.le_inf' _ _ (fun j _ => hc j)
    have habove (k : ℕ) :
        (Finset.Iic (n k)).inf' Finset.nonempty_Iic (fun j => ‖(f lam)^[j] x‖) ≤ ‖x‖ := by
      simpa only [iterate_zero_apply] using Finset.inf'_le (fun j => ‖(f lam)^[j] x‖)
        (Finset.mem_Iic.mpr (Nat.zero_le (n k)))
    exact le_liminf_of_le (isBoundedUnder_of ⟨‖x‖, habove⟩).isCoboundedUnder_flip
      (.of_forall hbelow)
  · exact (nonradial_inverse_radius_tendsto_zero lam x hj hrad n ht
      (Metric.isBounded_range_of_tendsto _ hlim)).2

private theorem cluster_of_frequently_mem {u : ℕ → ℂ} {C : Set ℂ}
    (hC : Bornology.IsBounded C) (hf : ∃ᶠ n in atTop, u n ∈ C) :
    ∃ w ∈ closure C, MapClusterPt w atTop u := by
  obtain ⟨w, hw, n, hn, hnw⟩ := tendsto_subseq_of_frequently_bounded hC hf
  exact ⟨w, hw, MapClusterPt.of_comp hn.tendsto_atTop hnw.mapClusterPt⟩

private theorem eventually_in_bounded_neighborhood {F : ℂ → ℂ} (hF : Continuous F)
    {x : ℂ} {L U : Set ℂ} (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hLU : L ⊆ U)
    (hnesc : ¬ Tendsto (fun j : ℕ => ‖F^[j] x‖) atTop atTop)
    (hcluster : ∀ w, MapClusterPt w atTop (fun j : ℕ => F^[j] x) → w ∈ L) :
    ∀ᶠ j in atTop, F^[j] x ∈ U := by
  classical
  let u : ℕ → ℂ := fun j => F^[j] x
  have hsmall : ∃ R : ℝ, ∃ᶠ j in atTop, ‖u j‖ < R := by
    simpa only [tendsto_atTop, not_forall, not_eventually, not_le] using hnesc
  obtain ⟨R, hR⟩ := hsmall
  have hball : ∃ᶠ j in atTop, u j ∈ Metric.closedBall (0 : ℂ) R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR.mono (fun _ h => h.le)
  obtain ⟨w, _, hw⟩ := cluster_of_frequently_mem Metric.isBounded_closedBall hball
  have hreturn : ∃ᶠ j in atTop, u j ∈ U :=
    mapClusterPt_iff_frequently.mp hw U (hU.mem_nhds (hLU (hcluster w hw)))
  by_contra hstay
  have hout : ∃ᶠ j in atTop, u j ∉ U := not_eventually.mp hstay
  -- A first exit after a visit to U lies in the compact image of its closure.
  let C := F '' closure U ∩ Uᶜ
  have hCb : Bornology.IsBounded C :=
    (hUb.isCompact_closure.image hF).isBounded.subset inter_subset_left
  have hexits : ∃ᶠ j in atTop, u j ∈ C := by
    refine frequently_atTop.mpr fun N => ?_
    obtain ⟨j, hjN, hj⟩ := frequently_atTop.mp hreturn N
    obtain ⟨k, hjk, hk⟩ := frequently_atTop.mp hout j
    have hex : ∃ m : ℕ, u (j + m) ∉ U :=
      ⟨k - j, by simpa only [Nat.add_sub_of_le hjk] using hk⟩
    have hm : Nat.find hex ≠ 0 := by
      intro hz
      exact (by simpa only [hz, Nat.add_zero] using Nat.find_spec hex : u j ∉ U) hj
    obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hprev : u (j + m) ∈ U := by
      by_contra hn
      exact Nat.find_min hex (by omega : m < Nat.find hex) hn
    refine ⟨j + Nat.find hex, by omega, ⟨?_, Nat.find_spec hex⟩⟩
    refine ⟨u (j + m), subset_closure hprev, ?_⟩
    simp only [u, hm', Nat.add_succ, iterate_succ_apply']
  obtain ⟨p, hp, hpc⟩ := cluster_of_frequently_mem hCb hexits
  have hpout : p ∈ Uᶜ :=
    (closure_minimal inter_subset_right hU.isClosed_compl) hp
  exact hpout (hLU (hcluster p hpc))

private theorem bounded_range_of_eventually_mem {u : ℕ → ℂ} {U : Set ℂ}
    (hU : Bornology.IsBounded U) (hu : ∀ᶠ j in atTop, u j ∈ U) :
    Bornology.IsBounded (range u) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  have hf : Bornology.IsBounded (u '' (Iio N)) := ((finite_Iio N).image u).isBounded
  apply (hU.union hf).subset
  rintro _ ⟨j, rfl⟩
  exact if hj : N ≤ j then Or.inl (hN j hj) else Or.inr ⟨j, lt_of_not_ge hj, rfl⟩

private theorem tendsto_infDist_of_cluster_mem {u : ℕ → ℂ} {L : Set ℂ}
    (hub : Bornology.IsBounded (range u))
    (hL : ∀ w, MapClusterPt w atTop u → w ∈ L) :
    Tendsto (fun j => Metric.infDist (u j) L) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  apply eventually_atTop.mp
  by_contra hnear
  have hfar : ∃ᶠ j in atTop, u j ∈ {z | ε ≤ Metric.infDist z L} ∩ range u := by
    simpa only [not_eventually, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg Metric.infDist_nonneg, not_lt, mem_inter_iff, mem_ofPred_eq, mem_range_self,
      and_true] using hnear
  obtain ⟨w, hw, hwc⟩ :=
    cluster_of_frequently_mem (hub.subset inter_subset_right) hfar
  have hclosed : IsClosed {z | ε ≤ Metric.infDist z L} :=
    isClosed_le continuous_const (Metric.continuous_infDist_pt L)
  have hlew := closure_minimal inter_subset_left hclosed hw
  have hle : ε ≤ Metric.infDist w L := hlew
  rw [Metric.infDist_zero_of_mem (hL w hwc)] at hle
  exact hε.not_ge hle

theorem exists_trapped_field_set_conditional
    (neighborhood : Specs.YeChenExp.MEndpointInjective.endpointLimitSet_injective_neighborhood_type) :
    Specs.YeChenExp.MTrapped.exists_trapped_field_set_type := by
  classical
  intro lam μ hstanding hfailure
  obtain ⟨hlam, hJ, hrep, hμ⟩ := hstanding
  have hconf := iterate_conformal hlam 1
  rw [iterate_one] at hconf
  have hcont : Continuous (f lam) := continuous_const.mul Complex.continuous_exp
  let S : Set ℂ := {x | ‖μ x‖ = 1}
  let Bad : Set ℂ := {x | ¬ (‖μ x‖ = 1 →
    x ∈ J lam ∧ x ≠ 0 ∧
    ¬ Tendsto (fun j : ℕ => ‖(f lam)^[j] x‖) atTop atTop ∧
    ¬ Specs.YeChenExp.MNonradial.IsRadial lam x ∧
    (¬ ∃ m p : ℕ, PeriodicPoint lam p ((f lam)^[m] x)))}
  have hgood := ae_field_nonradial lam hlam μ hμ
  have hbad : planeArea Bad = 0 := ae_iff.mp
    (hgood.mono fun x hx hunit =>
      let ⟨hxJ, hx0, hesc, hrad, hper, _⟩ := hx hunit
      ⟨hxJ, hx0, hesc, hrad, hper⟩)
  obtain ⟨N, hBadN, hnull, hNpre, heq, _, _⟩ :=
    invariant_off_null (f lam) μ Bad hconf hμ.2 hbad
  have hgoodAt (x : ℂ) (hx : x ∈ S \ N) :
      x ∈ J lam ∧ x ≠ 0 ∧
      ¬ Tendsto (fun j : ℕ => ‖(f lam)^[j] x‖) atTop atTop ∧
      ¬ Specs.YeChenExp.MNonradial.IsRadial lam x ∧
      (¬ ∃ m p : ℕ, PeriodicPoint lam p ((f lam)^[m] x)) :=
    (not_not.mp (show x ∉ Bad from fun hb => hx.2 (hBadN hb))) hx.1
  have hSpre : (f lam) ⁻¹' (S \ N) = S \ N := by
    ext x
    have hNx : f lam x ∈ N ↔ x ∈ N := Set.ext_iff.mp hNpre x
    change (‖μ (f lam x)‖ = 1 ∧ f lam x ∉ N) ↔ (‖μ x‖ = 1 ∧ x ∉ N)
    rw [hNx]
    by_cases hx : x ∈ N
    · simp [hx]
    · rw [← norm_pullback (f lam) μ x (hconf.2 x (mem_univ _)), heq hx]
  have hSmeas : NullMeasurableSet (S \ N) planeArea := by
    exact (hμ.1.1.norm.nullMeasurableSet_preimage (measurableSet_singleton (1 : ℝ))).diff
      (NullMeasurableSet.of_null hnull)
  let r (i : ℕ) : ℝ := 1 / (i + 1)
  have hr (i : ℕ) : 0 < r i := by dsimp [r]; positivity
  let E (i : ℕ) := (S \ N) ∩ ⋂ j : ℕ, {x | r i ≤ ‖(f lam)^[j] x‖}
  have hEm (i : ℕ) : NullMeasurableSet (E i) planeArea :=
    hSmeas.inter ((MeasurableSet.iInter fun j =>
      (isClosed_le continuous_const (hcont.iterate j).norm).measurableSet).nullMeasurableSet)
  have hcover : {x | ¬ (‖μ x‖ = 1 →
      MapClusterPt (0 : ℂ) atTop (fun j : ℕ => (f lam)^[j] x))} ⊆ N ∪ ⋃ i, E i := by
    intro x hx
    rw [mem_ofPred_eq, not_imp] at hx
    by_cases hxN : x ∈ N
    · exact Or.inl hxN
    have hxS : x ∈ S \ N := ⟨hx.1, hxN⟩
    have hne (j : ℕ) : (f lam)^[j] x ≠ 0 := by
      cases j with
      | zero => exact (hgoodAt x hxS).2.1
      | succ j => exact iterate_ne_zero hlam (Nat.succ_pos j) x
    obtain ⟨a, ha, halower⟩ := positive_orbit_lower_bound hne hx.2
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt ha
    exact Or.inr (mem_iUnion.mpr ⟨i, hxS, mem_iInter.mpr fun j => hi.le.trans (halower j)⟩)
  have hEpos : planeArea (⋃ i, E i) ≠ 0 := by
    intro hzero
    exact hfailure (ae_iff.mpr (measure_mono_null hcover (measure_union_null hnull hzero)))
  obtain ⟨i, hAi⟩ := exists_measure_pos_of_not_measure_iUnion_null hEpos
  let c := r i / 8
  have hc : 0 < c := div_pos (hr i) (by norm_num)
  have hc' : c < 1 / 4 := by
    have hri : r i ≤ 1 := by
      dsimp [r]
      exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i])
    dsimp [c]
    linarith
  let L := endpointLimitSet lam c
  obtain ⟨V, hVo, hVb, hLV, hVi⟩ := neighborhood lam c hlam hJ hrep hc hc'
  let O := V ∩ {z : ℂ | c / 2 < ‖z‖}
  have hOo : IsOpen O := hVo.inter (isOpen_lt continuous_const continuous_norm)
  have hOb : Bornology.IsBounded O := hVb.subset inter_subset_left
  have hLO : L ⊆ O := by
    intro w hw
    have hnorm := endpointLimitSet_norm_ge hw
    exact ⟨hLV hw, (show c / 2 < c by linarith).trans_le hnorm⟩
  have hdata (x : ℂ) (hx : x ∈ E i) :
      4 * c < ⨅ j : ℕ, ‖(f lam)^[j] x‖ := by
    have hri : r i ≤ ⨅ j : ℕ, ‖(f lam)^[j] x‖ :=
      le_ciInf fun j => mem_iInter.mp hx.2 j
    have hpos := hr i
    dsimp [c]
    linarith
  have hcluster (x : ℂ) (hx : x ∈ E i) (w : ℂ)
      (hw : MapClusterPt w atTop (fun j : ℕ => (f lam)^[j] x)) : w ∈ L := by
    obtain ⟨hxJ, _, _, hrad, _⟩ := hgoodAt x hx.1
    apply orbit_cluster_mem_endpointLimitSet hxJ hrad _ hw
    intro j
    have hj : r i ≤ ‖(f lam)^[j] x‖ := mem_iInter.mp hx.2 j
    have hpos := hr i
    dsimp [c]
    linarith
  have hstay (x : ℂ) (hx : x ∈ E i) : ∀ᶠ j in atTop, (f lam)^[j] x ∈ O :=
    eventually_in_bounded_neighborhood hcont hOo hOb hLO
      (hgoodAt x hx.1).2.2.1 (hcluster x hx)
  refine ⟨c, N, E i, O, hc, hc', hnull, hNpre, hSpre, hEm i, hAi,
    inter_subset_left, ?_, hOo, hOb, hLO, inter_subset_right,
    hVi.mono inter_subset_left, ?_⟩
  · intro x hx
    obtain ⟨_, _, hesc, hrad, hper⟩ := hgoodAt x hx.1
    have hb := bounded_range_of_eventually_mem hOb (hstay x hx)
    exact ⟨hdata x hx, hesc, hrad, hper, hb, hcluster x hx,
      tendsto_infDist_of_cluster_mem hb (hcluster x hx)⟩
  · let T := (⋂ j : ℕ, ((f lam)^[j]) ⁻¹' O) ∩ (S \ N)
    change 0 < planeArea T
    by_contra! hT
    obtain ⟨_, hnullT, _⟩ := grand_orbit_null (f lam) T hconf (nonpos_iff_eq_zero.mp hT)
    have hsub : E i ⊆ {z | ∃ m n : ℕ, z ∈ ((f lam)^[m]) ⁻¹' (((f lam)^[n]) '' T)} := by
      intro x hx
      obtain ⟨m, hm⟩ := eventually_atTop.mp (hstay x hx)
      have hinv : MapsTo (f lam) (S \ N) (S \ N) := by
        intro y hy
        simpa only [← mem_preimage, hSpre] using hy
      have hmT : (f lam)^[m] x ∈ T := by
        refine ⟨mem_iInter.mpr fun j => ?_, hinv.iterate m hx.1⟩
        change (f lam)^[j] ((f lam)^[m] x) ∈ O
        rw [← iterate_add_apply]
        exact hm _ (by omega)
      exact ⟨m, 0, (f lam)^[m] x, hmT, rfl⟩
    exact hAi.ne' (measure_mono_null hsub hnullT)

end YeChenExp

theorem _root_.«YeChenExp».«exists_trapped_field_set» : _root_.«Specs».«YeChenExp».«MTrapped».«exists_trapped_field_set_type» :=
  @_root_.«YeChenExp».«exists_trapped_field_set_conditional» (@_root_.«YeChenExp».«endpointLimitSet_injective_neighborhood»)
