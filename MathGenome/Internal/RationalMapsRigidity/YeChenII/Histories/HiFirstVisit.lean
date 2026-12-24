import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiFirstVisit
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrEntry
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiTestChoices
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Samehistory
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiTwoDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrEntry
open Filter Set
open scoped ENNReal Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

open HiFirstVisitSpec LimitSpec HiTwoDefsSpec HiTestsSpec HistorySpec
open HiLevelSequenceSpec HiTargetDefsSpec
open private sphericalDist_comm from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private active_finite max_radius_tendsto ofReal_lt_critical_distance test_size_pos
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiTestChoices

private theorem chart_coordinate_distance (k : SphereCoordinate) (phase : DiskSpec.UnitPhase)
    {c : S} (hc : c ∈ (sphereCoordinate k).source) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    criticalCoordinateDistance c (A k phase c r z) = ENNReal.ofReal (r * ‖z‖) := by
  change HiTwoDefsSpec.criticalCoordinateDistance c (A k phase c r z) = _
  rw [HiTwoDefsSpec.criticalCoordinateDistance, sphericalDist_comm,
    physicalChart_dist k phase c hc r hr z, ite_eq_right (Real.arctan_lt_pi_div_two _).ne,
    Real.tan_arctan]

private theorem chart_coordinate_of_le (k : SphereCoordinate) (phase : DiskSpec.UnitPhase)
    {c y : S} (hc : c ∈ (sphereCoordinate k).source) {r T : ℝ} (hr : 0 < r)
    (hT : 0 ≤ T) (hy : criticalCoordinateDistance c y ≤ ENNReal.ofReal (r * T)) :
    ∃ z : ℂ, A k phase c r z = y ∧ ‖z‖ ≤ T := by
  have hne : sphericalDist y c ≠ Real.pi / 2 := by
    intro he
    change HiTwoDefsSpec.criticalCoordinateDistance c y ≤ _ at hy
    rw [HiTwoDefsSpec.criticalCoordinateDistance, ite_eq_left he] at hy
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hy)
  have hlt : sphericalDist c y < Real.pi / 2 := by
    change DiskSpec.sphericalDist c y < Real.pi / 2
    rw [sphericalDist_comm]
    exact lt_of_le_of_ne (Real.arcsin_le_pi_div_two _) hne
  have hnonneg : 0 ≤ sphericalDist c y :=
    Real.arcsin_nonneg.mpr (D12Complex.Chordal.chordal_nonneg _ _)
  obtain ⟨t, hdt, ht⟩ := exists_between hlt
  have hmem : y ∈ DiskSpec.sphericalDisk c t := hdt
  rw [← physicalChart_disk k phase c hc r hr t (hnonneg.trans hdt.le) ht] at hmem
  obtain ⟨z, _, hz⟩ := hmem
  refine ⟨z, hz, (mul_le_mul_iff_of_pos_left hr).mp ?_⟩
  rw [← hz, chart_coordinate_distance k phase hc hr] at hy
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr.le hT)).mp hy

private theorem coordinate_clearance (B : ℝ) (hB : 0 < B) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (s : ℝ), 0 ≤ s → s ≤ B → ∀ c y : S,
      ENNReal.ofReal s < criticalCoordinateDistance c y → κ * s ≤ sphericalDist y c := by
  let t : ℝ := Real.pi / 4
  have ht : 0 < t := by positivity
  have ht' : t < Real.pi / 2 := by dsimp [t]; linarith [Real.pi_pos]
  have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht'⟩
  refine ⟨min (Real.cos t) (t / B), lt_min hcos (div_pos ht hB), ?_⟩
  intro s hs hsB c y hy
  by_cases h : t ≤ sphericalDist y c
  · calc
      min (Real.cos t) (t / B) * s ≤ (t / B) * s :=
        mul_le_mul_of_nonneg_right (min_le_right ..) hs
      _ ≤ (t / B) * B := mul_le_mul_of_nonneg_left hsB (div_nonneg ht.le hB.le)
      _ = t := div_mul_cancel₀ _ hB.ne'
      _ ≤ sphericalDist y c := h
  let d := sphericalDist y c
  have hdt : d < t := lt_of_not_ge h
  have hd : 0 ≤ d := Real.arcsin_nonneg.mpr (D12Complex.Chordal.chordal_nonneg _ _)
  have hdh : d < Real.pi / 2 := hdt.trans ht'
  have hcd : Real.cos t ≤ Real.cos d :=
    Real.cos_le_cos_of_nonneg_of_le_pi hd (ht'.le.trans (by linarith [Real.pi_pos])) hdt.le
  have hdc : 0 < Real.cos d := hcos.trans_le hcd
  change ENNReal.ofReal s < HiTwoDefsSpec.criticalCoordinateDistance c y at hy
  rw [HiTwoDefsSpec.criticalCoordinateDistance, ite_eq_right hdh.ne] at hy
  have hst : s < Real.tan d := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs).mp hy
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hdc] at hst
  calc
    min (Real.cos t) (t / B) * s ≤ Real.cos t * s :=
      mul_le_mul_of_nonneg_right (min_le_left ..) hs
    _ ≤ Real.cos d * s := mul_le_mul_of_nonneg_right hcd hs
    _ ≤ Real.sin d := by linarith
    _ ≤ d := by rcases hd.eq_or_lt with hzero | hp
                · simp [← hzero]
                · exact (Real.sin_lt hp).le

private theorem bounded_coordinate_limit (u : FreeUltrafilter) (T : ℝ) {z : ℕ → ℂ}
    (hz : ∀ᶠ n in freeFilter u, ‖z n‖ ≤ T) :
    ∃ ζ : ℂ, ‖ζ‖ ≤ T ∧ Tendsto z (freeFilter u) (𝓝 ζ) := by
  have hm : Metric.closedBall (0 : ℂ) T ∈ u.val.map z := by
    change ∀ᶠ n in freeFilter u, z n ∈ Metric.closedBall (0 : ℂ) T
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  obtain ⟨ζ, hζ, hlim⟩ := (isCompact_closedBall (0 : ℂ) T).ultrafilter_le_nhds' (u.val.map z) hm
  exact ⟨ζ, by simpa only [Metric.mem_closedBall, dist_zero_right] using hζ, hlim⟩


set_option maxHeartbeats 1200000 in
theorem firstEntryFirstVisit_conditional :
    TrEntrySpec.historyEntryWitness_type → firstEntryFirstVisit_type := by
  classical
  intro entry d hd f x H u b μ k phase σ aStar R kStar vStar a δ lam t D
    hsetup hμ hx havoid hleb hv hbad ht hret hslack hD
  let : NeBot (freeFilter u) := inferInstanceAs (NeBot u.val.toFilter)
  let good := firstEntryGood f x H u b
  let bad := firstEntryBad f x H u b
  let active := activeCriticalSet f x
  let r (n : ℕ) (c : S) := maxLevelRadius f H (b n) c
  let m (n : ℕ) (c : S) := firstEntryCutoff f x H u b n (D n) lam t c
  let s (n : ℕ) (c : S) := firstEntryUnit f x H u b n (D n) lam t R c
  let Q (n : ℕ) := (HiTestsSpec.badFirstVisit f x H u b a n).untopD 0
  let goodHit (n j : ℕ) (c : S) :=
    criticalCoordinateDistance c (ratIterate f j x) ≤ ENNReal.ofReal (δ * s n c)
  have hH := hsetup.1
  have hb := hsetup.2.1
  have hsep := hsetup.2.2.1
  have haStar := hsetup.2.2.2.1
  have hR := hsetup.2.2.2.2.1
  have hRbound := hsetup.2.2.2.2.2.1
  obtain ⟨ha, ha', hδ, hδ1, hδa, _⟩ := hslack
  have hlam : 0 < lam := (half_pos haStar).trans hret.1
  have hdisj : Disjoint (forwardOrbit f x) (criticalSet univ f.val) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨j, rfl⟩ hc
    exact havoid j hc
  obtain ⟨_, _, hJulia, ε, hε, hinactive, _⟩ := orbitAvoid hd f x hx hdisj
  have hactiveJ {c : S} (hc : c ∈ active) : c ∈ juliaSet f := hJulia hc.1
  have hfactive : active.Finite := active_finite hd f x
  have hfgood : good.Finite := hfactive.subset fun _ hc => hc.1
  have hfbad : bad.Finite := hfactive.subset sdiff_subset
  obtain ⟨hrpos, hrmono, _, _⟩ := maxLevelRadius_properties f x H hH
  have hbound (n : ℕ) (c : S) : r n c ≤ R :=
    max_le (hRbound 0 _ _) (hRbound 1 _ _)
  have hunits (n : ℕ) (c : S) (hc : c ∈ criticalSet univ f.val) :
      (0 < s n c ∧ s n c ≤ R ∧ ∀ i, twoLevelRadius f H i (b n + m n c) c ≤ s n c) ∧
      ∀ j : ℕ, 1 ≤ j → j < m n c → ∀ q ∈ active,
        ENNReal.ofReal (lam * t q * r n q) < criticalCoordinateDistance q (ratIterate f j c) :=
    firstEntryUnitTests f x H u b σ aStar R n (D n) lam t hsetup c hc
  have hbadUnit (n : ℕ) {c : S} (hc : c ∈ bad) : s n c = r n c := by
    change HiTestsSpec.firstEntryUnit f x H u b n (D n) lam t R c = _
    rw [HiTestsSpec.firstEntryUnit, ite_eq_left hc.1, HiTestsSpec.firstEntryCutoff, ite_eq_right hc.2,
      Nat.add_zero]
    rfl
  have hgoodUnit (n : ℕ) {c : S} (hc : c ∈ good) :
      s n c = maxLevelRadius f H (b n + m n c) c := by
    change HiTestsSpec.firstEntryUnit f x H u b n (D n) lam t R c = _
    rw [HiTestsSpec.firstEntryUnit, ite_eq_left hc.1]
    rfl
  have hQ (n : ℕ) : HiTestsSpec.badFirstVisit f x H u b a n = (Q n : WithTop ℕ) := by
    obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp (hD n).2.1
    change HiTestsSpec.badFirstVisit f x H u b a n =
      ((HiTestsSpec.badFirstVisit f x H u b a n).untopD 0 : ℕ)
    rw [← hj]
    rfl
  have hQpos : ∀ᶠ n in freeFilter u, 0 < Q n := by
    have he := (firstEntryVisitDepths hd f x H u b σ aStar R a hsetup hx havoid hbad ha ha').2.1 0
    filter_upwards [he.filter_mono u.property] with n hn
    rw [hQ n] at hn
    exact WithTop.coe_lt_coe.mp hn
  have hQfirst (n : ℕ) :=
    (firstVisitTime_eq_coe (fun j => ∃ q ∈ bad,
      criticalCoordinateDistance q (ratIterate f j x) ≤ ENNReal.ofReal (a * r n q))
      (Q n)).mp (hQ n)
  -- If no good label is visited before the first bad one, transfer at the bad landing.
  have hegood : ∀ᶠ n in freeFilter u, ∃ j < Q n, ∃ p ∈ good, goodHit n j p := by
    by_contra h
    have hnone : ∀ᶠ n in freeFilter u, ¬ ∃ j < Q n, ∃ p ∈ good, goodHit n j p :=
      Ultrafilter.eventually_not.mpr h
    obtain ⟨q, hq, hvisit⟩ := (Ultrafilter.eventually_exists_mem_iff (f := u.val) hfbad).mp
      (Eventually.of_forall fun n => (hQfirst n).1)
    obtain ⟨α, haα, hα⟩ := exists_between (show a < aStar / 2 by linarith)
    have hαpos := ha.trans haα
    have hchart := ht.1 q hq.1
    have hqlam : α < lam * t q := by rw [ht.2.2 q hq, mul_one]; exact hα.trans hret.1
    have hcoord : ∀ᶠ n in freeFilter u, ∃ z : ℂ,
        A (k q) (phase q) q (r n q) z = ratIterate f (Q n) x ∧ ‖z‖ ≤ a :=
      hvisit.mono fun n hn => chart_coordinate_of_le (k q) (phase q) hchart
        (hrpos q _) ha.le (by simpa only [mul_comm] using hn)
    let z (n : ℕ) : ℂ := if hz : ∃ w : ℂ,
        A (k q) (phase q) q (r n q) w = ratIterate f (Q n) x ∧ ‖w‖ ≤ a
      then hz.choose else 0
    have hz : ∀ᶠ n in freeFilter u,
        A (k q) (phase q) q (r n q) (z n) = ratIterate f (Q n) x ∧ ‖z n‖ ≤ a :=
      hcoord.mono fun n hn => by simpa only [z, dite_eq_left hn] using hn.choose_spec
    obtain ⟨ζ, hζ, hzlim⟩ := bounded_coordinate_limit u a (hz.mono fun _ hn => hn.2)
    choose sys hsys using fun n => hsep.2 q (b n)
    let hist (n : ℕ) : LevelHistory f :=
      { seed := H (sys n)
        admissible := (hH.2 (sys n)).1
        base := b n
        length := max 1 (Q n)
        length_pos := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
        source := x
        source_mem_julia := hx
        source_mem_level := by
          have hdj := (hH.2 (sys n)).2 x (mem_insert x _)
          exact fun hn => disjoint_left.mp hdj hn ⟨_, rfl⟩ }
    obtain ⟨⟨τ, hτ, htrip⟩, l, v, hl, hv', hcompare⟩ :=
      (samehistory_uniform f x H hH).1
    have hsub : range (fun p : ℕ × ℕ => LeveldefsSpec.levelDomain f (hist p.1).seed p.2) ⊆
        range (fun p : Fin 2 × ℕ => twoLevelDomain f H p.1 p.2) := by
      rintro _ ⟨⟨n, j⟩, rfl⟩
      exact ⟨⟨sys n, j⟩, rfl⟩
    let data : LevelHistorySequence f u :=
      { history := hist
        base_tendsto := hb.mono_left u.property
        uniform_thickness := ⟨⟨τ, hτ, fun U hU => htrip U (hsub hU)⟩, l, v, hl, hv',
          fun U hU => hcompare U (hsub hU)⟩
        uniform_decay := by
          intro e he
          obtain ⟨N, hN⟩ := (samehistory_uniform f x H hH).2.2.1 e he
          exact ⟨N, fun n j hj c hc => hN (sys n) j hj c hc⟩ }
    let cuts (n : ℕ) : HistoryCutoffs f := fun c => (m n c.val : ℕ∞)
    let units (n : ℕ) : HistoryUnits f := fun c =>
      ⟨s n c.val, (hunits n c.val c.property).1.1⟩
    have hcuts : HasTransferCutoffs data cuts units := by
      refine ⟨R, hR, Eventually.of_forall fun n => ⟨fun c => (hunits n c.val c.property).1.2.1, ?_⟩⟩
      intro c j hj
      have he : m n c.val = j := ENat.natCast_inj.mp hj
      subst j
      exact (hunits n c.val c.property).1.2.2 (sys n)
    obtain ⟨C, hC, hsafe⟩ := hsetup.2.2.2.2.2.2
    have hCpos : 0 < C := one_pos.trans_le hC
    have htarget : HasTransferTarget data (k q) (phase q) q (fun n => r n q) α := by
      refine ⟨1 / C, C, Eventually.of_forall fun n => ?_⟩
      have hsmall : A (k q) (phase q) q (r n q) '' Metric.closedBall 0 (4 * α) ⊆
          A (k q) (phase q) q (r n q) '' Metric.closedBall 0 (4 * aStar) :=
        image_mono (Metric.closedBall_subset_closedBall (by linarith))
      have hs w hw := hsafe (k q) (phase q) q hchart (sys n) (b n) (hsys n) w (hsmall hw)
      have hqmem : q ∈ A (k q) (phase q) q (r n q) '' Metric.closedBall 0 (4 * α) := by
        refine ⟨0, Metric.mem_closedBall_self (by positivity), ?_⟩
        change DiskSpec.rotationAt (k q) (phase q) q (DiskSpec.sphereFinite ((r n q : ℂ) * 0)) = q
        rw [mul_zero]
        exact rotationAt_center (k q) (phase q) q hchart
      refine ⟨hq.1.2, hactiveJ hq.1, hchart, hrpos q _, hαpos, one_div_pos.mpr hCpos, hCpos,
        ?_, ?_, ?_, ?_⟩
      · change (1 / C) * r n q ≤ twoLevelRadius f H (sys n) (b n) q
        rw [one_div, mul_comm, ← div_eq_mul_inv]
        exact (hs q hqmem).2.1
      · exact (hs q hqmem).2.2.1
      · exact fun w hw => (hs w hw).1
      · intro w hw
        refine ⟨?_, (hs w hw).2.2.1⟩
        change (1 / C) * r n q ≤ twoLevelRadius f H (sys n) (b n) w
        rw [one_div, mul_comm, ← div_eq_mul_inv]
        exact (hs w hw).2.1
    have hearly : HasEarlyCriticalDiskExclusion u cuts (fun n => A (k q) (phase q) q (r n q)) α := by
      refine Eventually.of_forall fun n c j hj hjm => ?_
      rintro ⟨w, hw, hwj⟩
      have htest := (hunits n c.val c.property).2 j hj (ENat.natCast_lt_natCast.mp hjm) q hq.1
      change A (k q) (phase q) q (r n q) w = ratIterate f j c.val at hwj
      rw [← hwj, chart_coordinate_distance (k q) (phase q) hchart (show 0 < r n q from hrpos q (b n)) w] at htest
      have hwn : ‖w‖ < α := by simpa only [DiskSpec.disk, Metric.mem_ball, dist_zero_right] using hw
      have hle : r n q * ‖w‖ ≤ lam * t q * r n q := by
        rw [mul_comm (lam * t q)]
        exact mul_le_mul_of_nonneg_left (hwn.trans hqlam).le (hrpos q _).le
      exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal hle)) htest
    have hland : ∀ᶠ n in freeFilter u,
        A (k q) (phase q) q (r n q) (z n) = (data.history n).mark 0 := by
      filter_upwards [hz, hQpos] with n hn hp
      change A (k q) (phase q) q (r n q) (z n) = ratIterate f (max 1 (Q n) - 0) x
      simpa only [Nat.sub_zero, max_eq_right (Nat.succ_le_iff.mpr hp)] using hn.1
    have hsource : ScaleIsBigO (freeFilter u)
        (fun n => sphericalDist (data.history n).source x)
        (fun n => (data.history n).radius (Fin.last (data.history n).length)) := by
      constructor
      · obtain ⟨⟨K, hK, hcmp⟩, _, _⟩ := ind_two f x H σ hH hsep
        filter_upwards [hz, hQpos] with n hn hp
        have hmem : ratIterate f (Q n) x ∈ A (k q) (phase q) q (r n q) ''
            Metric.closedBall 0 (4 * aStar) :=
          ⟨z n, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith [hn.2]), hn.1⟩
        have hs := (hsafe (k q) (phase q) q hchart (sys n) (b n) (hsys n) _ hmem).2.2.2
        have hsep' : IsLevelSeparated f H σ (sys n) (b n + Q n) x := by
          change σ ≤ sphericalDistToSet ((f.val^[b n + Q n]) x) (H (sys n))
          rw [Function.iterate_add_apply]
          exact hs
        have hrad : 0 < twoLevelRadius f H (sys n) (b n + max 1 (Q n)) x := by
          rw [max_eq_right hp]
          exact (mul_pos hK (hrpos x _)).trans_le (hcmp x _ (sys n) hsep').1
        change 0 < CoverdefsSpec.coveringRadius (historyLevel f (H (sys n)) (b n) (max 1 (Q n)))
          (ratIterate f (max 1 (Q n) - max 1 (Q n)) x)
        rw [Nat.sub_self]
        exact hrad
      · have hzero : sphericalDist x x = 0 := by
          let : MetricSpace S := sphericalSpace
          rw [← sphericalSpace_dist, dist_self]
        simp only [show ∀ n, (data.history n).source = x from fun _ => rfl, hzero]
        exact Asymptotics.isBigO_zero _ _
    obtain ⟨κ, hκ, hclear⟩ := coordinate_clearance R hR
    let γ := min (κ * δ) (ε / R)
    have hγ : 0 < γ := lt_min (mul_pos hκ hδ) (div_pos hε hR)
    have hmarks : ∀ᶠ n in freeFilter u, ∀ i : Fin ((data.history n).length + 1), 1 ≤ i.val →
        ∀ c : HistoryCriticalPoint f,
          γ * (units n c).val ≤ sphericalDist ((data.history n).mark i) c.val := by
      filter_upwards [hnone, hQpos] with n hn hpos i hi c
      let j := Q n - i.val
      have hj : j < Q n := Nat.sub_lt hpos hi
      change γ * s n c.val ≤ sphericalDist (ratIterate f (max 1 (Q n) - i.val) x) c.val
      rw [max_eq_right hpos]
      change γ * s n c.val ≤ sphericalDist (ratIterate f j x) c.val
      obtain ⟨hspos, hsbound, _⟩ := (hunits n c.val c.property).1
      by_cases hc : c.val ∈ active
      · have hh : ENNReal.ofReal (δ * s n c.val) <
            criticalCoordinateDistance c.val (ratIterate f j x) := by
          by_cases hg : c.val ∈ good
          · exact lt_of_not_ge (fun hh => hn ⟨j, hj, c.val, hg, hh⟩)
          · have hbc : c.val ∈ bad := ⟨hc, hg⟩
            rw [hbadUnit n hbc]
            exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hδa.le (hrpos _ _).le)).trans_lt
              (lt_of_not_ge fun hh => (hQfirst n).2 j hj ⟨c.val, hbc, hh⟩)
        have hle : δ * s n c.val ≤ R := (mul_le_of_le_one_left hspos.le hδ1.le).trans hsbound
        calc
          γ * s n c.val ≤ (κ * δ) * s n c.val :=
            mul_le_mul_of_nonneg_right (min_le_left ..) hspos.le
          _ ≤ sphericalDist (ratIterate f j x) c.val := by
            rw [mul_assoc]
            exact hclear _ (mul_nonneg hδ.le hspos.le) hle _ _ hh
      · calc
          γ * s n c.val ≤ (ε / R) * s n c.val :=
            mul_le_mul_of_nonneg_right (min_le_right ..) hspos.le
          _ ≤ (ε / R) * R := mul_le_mul_of_nonneg_left hsbound (div_nonneg hε.le hR.le)
          _ = ε := div_mul_cancel₀ _ hR.ne'
          _ ≤ sphericalDist (ratIterate f j x) c.val := hinactive j _ ⟨c.property, hc⟩
    have hζdisk : ζ ∈ DiskSpec.disk 0 α := by
      simpa only [DiskSpec.disk, Metric.mem_ball, dist_zero_right] using hζ.trans_lt haα
    obtain ⟨_, _, B, _, hB⟩ := entry hd data μ kStar (k q) (phase q) x q vStar
      (fun n => r n q) α cuts units z ζ hμ hleb hv hcuts htarget hearly hland hzlim
      hζdisk hsource γ hγ hmarks
    exact hq.2 ⟨hq.1, B, hB.mono fun n ⟨I, hI⟩ => ⟨(data.history n).length, I, hI.1⟩⟩

  -- Select fixed labels and retain the first good time at each index.
  let L (n : ℕ) := (firstVisitTime (fun j => ∃ p ∈ good, goodHit n j p)).untopD 0
  have hL : ∀ᶠ n in freeFilter u,
      (∃ p ∈ good, goodHit n (L n) p) ∧ L n < Q n ∧
        ∀ j < L n, ∀ c ∈ good, ¬ goodHit n j c := by
    filter_upwards [hegood] with n ⟨j, hj, hvisit⟩
    let hit (j : ℕ) := ∃ p ∈ good, goodHit n j p
    have hfin : firstVisitTime hit ≠ ⊤ := fun he =>
      (firstVisitTime_eq_top hit).mp he j hvisit
    obtain ⟨l, hl⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hLl : L n = l := by
      change (firstVisitTime hit).untopD 0 = l
      rw [← hl]
      rfl
    obtain ⟨hv, hfirst⟩ := (firstVisitTime_eq_coe hit l).mp hl.symm
    rw [hLl]
    exact ⟨hv, (le_of_not_gt fun hh => hfirst j hh hvisit).trans_lt hj,
      fun j' hj' c hc hh => hfirst j' hj' ⟨c, hc, hh⟩⟩
  obtain ⟨p, hp, hpvisit⟩ := (Ultrafilter.eventually_exists_mem_iff (f := u.val) hfgood).mp
    (hL.mono fun _ hn => hn.1)
  have hLpos : ∀ᶠ n in freeFilter u, 1 ≤ L n := by
    have hne : ratIterate f 0 x ≠ p := by
      intro he
      apply havoid 0
      change ratIterate f 0 x ∈ criticalSet univ f.val
      rw [he]
      exact hp.1.2
    have hdpos : 0 < sphericalDist (ratIterate f 0 x) p := by
      let : MetricSpace S := sphericalSpace
      rw [← sphericalSpace_dist]
      exact dist_pos.mpr hne
    have htend := (max_radius_tendsto hH (hactiveJ hp.1) hb).const_mul δ
    have hsmall := ((tendsto_order.mp (show Tendsto (fun n => δ * r n p) atTop (𝓝 0)
        by simpa only [mul_zero] using htend)).2 _ hdpos).filter_mono u.property
    filter_upwards [hpvisit, hsmall] with n hn hs
    by_contra! he
    have h0 : L n = 0 := Nat.lt_one_iff.mp he
    change criticalCoordinateDistance p (ratIterate f (L n) x) ≤ ENNReal.ofReal (δ * s n p) at hn
    rw [h0, hgoodUnit n hp] at hn
    exact (not_le_of_gt (ofReal_lt_critical_distance hne hs)) (hn.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (hrmono p (Nat.le_add_right _ _)) hδ.le)))
  have hOrbit : ∀ᶠ n in freeFilter u,
      1 ≤ m n p ∧ m n p < D n ∧
      firstEntryHit f x H (b n) lam t p = (m n p : WithTop ℕ) ∧
      ∃ q ∈ active, criticalCoordinateDistance q (ratIterate f (m n p) p) ≤
        ENNReal.ofReal (lam * t q * r n q) := by
    filter_upwards [hL, hpvisit] with n hl hvp
    have hcut (h : m n p = D n) : False := by
      have hstrict := (hD n).2.2 p hp (L n) (by rw [hQ n]; exact WithTop.coe_le_coe.mpr hl.2.1.le)
      change criticalCoordinateDistance p (ratIterate f (L n) x) ≤ ENNReal.ofReal (δ * s n p) at hvp
      rw [hgoodUnit n hp, h] at hvp
      exact (not_le_of_gt hstrict) (hvp.trans (ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_left (hrpos p _).le hδ1.le)))
    have hmin : m n p = min ((firstEntryHit f x H (b n) lam t p).untopD (D n)) (D n) := by
      change HiTestsSpec.firstEntryCutoff f x H u b n (D n) lam t p = _
      rw [HiTestsSpec.firstEntryCutoff, ite_eq_left hp]
    have hmD : m n p < D n := lt_of_le_of_ne (by rw [hmin]; exact min_le_right ..) hcut
    let J := firstEntryHit f x H (b n) lam t p
    have hJfin : J ≠ ⊤ := by
      intro he
      apply hcut
      simpa [J, he] using hmin
    obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp hJfin
    have hmm : m n p = j := by
      change m n p = min (J.untopD (D n)) (D n) at hmin
      rw [← hj, WithTop.untopD_coe] at hmin
      have hjD : j ≤ D n := by by_contra! h; exact hcut (hmin.trans (min_eq_right h.le))
      exact hmin.trans (min_eq_left hjD)
    rw [hmm]
    have hh := ((firstVisitTime_eq_coe _ j).mp hj.symm).1
    exact ⟨hh.1, hmm ▸ hmD, hj.symm, hh.2⟩
  obtain ⟨q, hq, hqvisit⟩ := (Ultrafilter.eventually_exists_mem_iff (f := u.val) hfactive).mp
    (hOrbit.mono fun _ hn => hn.2.2.2)
  have htq := test_size_pos ht hq
  have hcoord : ∀ᶠ n in freeFilter u, ∃ z : ℂ,
      A (k q) (phase q) q (r n q) z = ratIterate f (m n p) p ∧ ‖z‖ ≤ lam * t q :=
    hqvisit.mono fun n hn => chart_coordinate_of_le (k q) (phase q) (ht.1 q hq)
      (hrpos q _) (mul_nonneg hlam.le htq.le) (by simpa only [mul_comm] using hn)
  let z (n : ℕ) : ℂ := if hz : ∃ w : ℂ,
      A (k q) (phase q) q (r n q) w = ratIterate f (m n p) p ∧ ‖w‖ ≤ lam * t q
    then hz.choose else 0
  have hz : ∀ᶠ n in freeFilter u,
      A (k q) (phase q) q (r n q) (z n) = ratIterate f (m n p) p ∧ ‖z n‖ ≤ lam * t q :=
    hcoord.mono fun n hn => by simpa only [z, dite_eq_left hn] using hn.choose_spec
  obtain ⟨ϖ, hϖ, hlim⟩ := bounded_coordinate_limit u _ (hz.mono fun _ hn => hn.2)
  have hθevent : ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ), ∀ c ∈ active, θ < lam * t c :=
    (eventually_all_finite hfactive).2 fun c hc =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (mul_pos hlam (test_size_pos ht hc)))
  obtain ⟨θ, hθ, hθbound⟩ := ((show ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ), 0 < θ from
    self_mem_nhdsWithin).and hθevent).exists
  obtain ⟨κ, hκ, hclear⟩ := coordinate_clearance (θ * R) (mul_pos hθ hR)
  refine ⟨p, q, L, z, ϖ, κ * θ, hp, hq, hlim, hϖ, mul_pos hκ hθ, ?_⟩
  filter_upwards [hL, hpvisit, hLpos, hOrbit, hz] with n hl hpv hLp ho hz'
  refine ⟨hLp, ?_, hpv, fun j hj c hc => lt_of_not_ge (hl.2.2 j hj c hc),
    ho.1, ho.2.1, ho.2.2.1, hz'.1, hz'.2, ?_⟩
  · rw [hQ n]
    exact WithTop.coe_lt_coe.mpr hl.2.1
  · intro j hj hjm c hc
    rw [mul_assoc]
    apply hclear _ (mul_nonneg hθ.le (hrpos c _).le)
      (mul_le_mul_of_nonneg_left (hbound n c) hθ.le)
    exact (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hθbound c hc).le (hrpos c _).le)).trans_lt
      ((hunits n p hp.1.2).2 j hj hjm c hc)

end YeChenII

theorem _root_.«YeChenII».«firstEntryFirstVisit» : _root_.«YeChenII».«HiFirstVisitSpec».«firstEntryFirstVisit_type» :=
  @_root_.«YeChenII».«firstEntryFirstVisit_conditional» (@_root_.«YeChenII».«historyEntryWitness»)
