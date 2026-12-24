import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiIntermediate
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrEntry
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Samehistory
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiWitnessScale
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiTests
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiOrbitAvoid
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiFirstVisit
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrEntry
open Filter Set Function
open scoped ENNReal Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

open HiIntermediateSpec LimitSpec TrDefWitnessSpec HiLevelSequenceSpec HiTargetDefsSpec
open HistorySpec
open private sphericalDist_nonneg sphericalDist_le_half_pi from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private half_le_arctan from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private uniformAdmissible_of_choices from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiWitnessScale

private theorem entry_coordinate_le {c y : S} {s : ℝ} (hs : 0 ≤ s) :
    criticalCoordinateDistance c y ≤ ENNReal.ofReal s ↔
      sphericalDist y c ≤ Real.arctan s := by
  have hnonneg := sphericalDist_nonneg y c
  have hhalf := sphericalDist_le_half_pi y c
  unfold criticalCoordinateDistance
  split_ifs with he
  · rw [he]
    simp [(Real.arctan_lt_pi_div_two s).not_ge]
  · have hlt := lt_of_le_of_ne hhalf he
    rw [ENNReal.ofReal_le_ofReal_iff hs, ← Real.arctan_le_arctan_iff,
      Real.arctan_tan (by linarith [Real.pi_pos]) hlt]

private theorem entry_coordinate_chart (k : SphereCoordinate) (v : UnitPhase)
    {p : S} (hp : p ∈ (sphereCoordinate k).source) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    criticalCoordinateDistance p (A k v p r z) = ENNReal.ofReal (r * ‖z‖) := by
  have he : A k v p r z = A k v p 1 ((r : ℂ) * z) := by simp [DiskSpec.A]
  rw [he, criticalCoordinateDistance_rotation k v p hp, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr]

private theorem entry_chart_of_visit (k : SphereCoordinate) (v : UnitPhase)
    {p y : S} (hp : p ∈ (sphereCoordinate k).source) {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    (hy : criticalCoordinateDistance p y ≤ ENNReal.ofReal (δ * r)) :
    ∃ z : ℂ, A k v p r z = y ∧ ‖z‖ ≤ δ := by
  have hy' := (entry_coordinate_le (mul_nonneg hδ hr.le)).1 hy
  have hdist : sphericalDist p y < Real.arctan (r * (δ + 1)) := by
    have he : sphericalDist p y = sphericalDist y p := by
      let : MetricSpace S := sphericalSpace
      rw [← sphericalSpace_dist, ← sphericalSpace_dist, dist_comm]
    rw [he]
    apply hy'.trans_lt (Real.arctan_strictMono ?_)
    nlinarith
  have hmem : y ∈ A k v p r '' disk 0 (Real.tan (Real.arctan (r * (δ + 1))) / r) := by
    rw [physicalChart_disk k v p hp r hr _ (Real.arctan_nonneg.mpr (by positivity))
      (Real.arctan_lt_pi_div_two _)]
    exact hdist
  obtain ⟨z, _, rfl⟩ := hmem
  rw [entry_coordinate_chart k v hp hr] at hy
  refine ⟨z, rfl, ?_⟩
  have hh := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hδ hr.le)).mp hy
  exact le_of_mul_le_mul_left (by simpa only [mul_comm δ r] using hh) hr

private theorem entry_interpolate {d : ℕ} {f : Rat d} {xStar p : S}
    {r : ℕ → ℝ} {M : ℕ} {B c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (hpos : ∀ h, 0 < r h) (hstep : ∀ h, c * r h ≤ r (h + 1))
    (hw : ∀ h ≤ M, ∃ (L : ℕ) (I : S → S), WeakWitness f xStar p (r h) B L I)
    {v : ℝ} (hv₀ : r M ≤ v) (hv₁ : v ≤ r 0) :
    ∃ (L : ℕ) (I : S → S), WeakWitness f xStar p v (B / c) L I := by
  classical
  have hv := (hpos M).trans_le hv₀
  have ex : ∃ h, r h ≤ v := ⟨M, hv₀⟩
  let h := Nat.find ex
  have hh : h ≤ M := Nat.find_min' ex hv₀
  have hlow : c * v ≤ r h := by
    cases he : h with
    | zero =>
      exact (mul_le_of_le_one_left hv.le hc₁).trans hv₁
    | succ j =>
      have hj : j < Nat.find ex := by
        change j < h
        rw [he]
        exact Nat.lt_succ_self j
      exact (mul_le_mul_of_nonneg_left (lt_of_not_ge (Nat.find_min ex hj)).le hc.le).trans (hstep j)
  obtain ⟨L, I, hI⟩ := hw h hh
  refine ⟨L, I, weakWitnessMono (weakWitnessRescale hI hv) ?_⟩
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by linarith [hI.2.2.2.2.1])
  apply max_le
  · exact ((div_le_one hv).2 (Nat.find_spec ex)).trans (one_le_inv₀ hc |>.2 hc₁)
  · apply (div_le_iff₀ (hpos h)).2
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hc).2 (by simpa only [mul_comm] using hlow)


open private levelRadius_pos_and_bounded from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Levels

set_option maxHeartbeats 1200000 in
theorem firstEntryIntermediate_conditional :
    HiFirstVisitSpec.firstEntryFirstVisit_type → TrEntrySpec.historyEntryWitness_type →
      firstEntryIntermediate_type := by
  classical
  intro first entry d hd f x H u b μ k phase σ aStar R kStar aμ a δ lam t D
    setup hμ hx havoid hLeb haμ hbad ht hretain hslack hdepth
  obtain ⟨p, q, L, z, ϖ, γorbit, hp, hq, hz, hϖ, hγorbit, hfirst⟩ :=
    first hd f x H u b μ k phase σ aStar R kStar aμ a δ lam t D
      setup hμ hx havoid hLeb haμ hbad ht hretain hslack hdepth
  obtain ⟨hH, hb, hsep, haStar, hR, hupper, C, hC, hsafe⟩ := setup
  have hpP : p ∈ HiActiveDefsSpec.activeCriticalSet f x := hp.1
  have hpc : p ∈ criticalSet univ f.val := hpP.2
  have hkp := ht.1 p hpP
  have htp := (ht.2.1 p hp).1
  obtain ⟨ha, _, hδ, _, hδa, hδt⟩ := hslack
  have hδα : δ < aStar * t p / 2 := by
    have := hδt p hpP
    linarith
  let α := (δ + aStar * t p / 2) / 2
  have hαδ : δ < α := by dsimp [α]; linarith
  have hα : 0 < α := hδ.trans hαδ
  have hαt : α < aStar * t p / 2 := by dsimp [α]; linarith
  have hαlam : α < lam * t p := by
    exact hαt.trans (by simpa only [div_mul_eq_mul_div] using
      mul_lt_mul_of_pos_right hretain.1 htp)
  have hαstar : α ≤ aStar := by
    have htp₁ := (ht.2.1 p hp).2.1
    linarith [mul_le_mul_of_nonneg_left htp₁ haStar.le]
  obtain ⟨_, _, hJulia, ε, hε, hsepOrbit, _⟩ := orbitAvoid hd f x hx
    (disjoint_left.2 (by rintro _ ⟨j, rfl⟩ hj; exact havoid j hj))
  have hpJ : p ∈ juliaSet f := hJulia hpP.1
  obtain ⟨rpos, ranti, _, rdecay⟩ := maxLevelRadius_properties f x H hH
  obtain ⟨thick, _, decay, _⟩ := samehistory_uniform f x H hH
  obtain ⟨_, ⟨c₀, hc₀, hstep⟩, _⟩ := ind_two f x H σ hH hsep
  let M := fun n => firstEntryCutoff f x H u b n (D n) lam t p
  let cut := fun n => firstEntryCutoff f x H u b n (D n) lam t
  let s := fun n => HiTestsSpec.firstEntryUnit f x H u b n (D n) lam t R
  let r := fun n h => HiTwoDefsSpec.maxLevelRadius f H (b n + h) p
  let units := fun n h => intermediateUnits f x H u b n (D n) lam t R p h
  have hr (n h : ℕ) : 0 < r n h := rpos p _
  have hrR (n h : ℕ) : r n h ≤ R := max_le (hupper 0 _ _) (hupper 1 _ _)
  have hrmono (n : ℕ) : Antitone (r n) := fun _ _ h => ranti p (Nat.add_le_add_left h _)
  have hsp (n : ℕ) : s n p = r n (M n) := by
    dsimp [s, r, M]
    unfold HiTestsSpec.firstEntryUnit
    rw [ite_eq_left hpP]
  have sBounds (n : ℕ) (z : S) :
      0 < s n z ∧ s n z ≤ R ∧
        ∀ i, HiTwoDefsSpec.twoLevelRadius f H i (b n + cut n z) z ≤ s n z := by
    unfold s HiTestsSpec.firstEntryUnit
    by_cases hz : z ∈ HiActiveDefsSpec.activeCriticalSet f x
    · rw [ite_eq_left hz]
      refine ⟨rpos z _, max_le (hupper 0 _ _) (hupper 1 _ _), ?_⟩
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · rw [ite_eq_right hz]
      exact ⟨hR, le_rfl, fun i => hupper i _ _⟩
  have hUnits (n h : ℕ) (c : S) :
      0 < units n h c ∧ units n h c ≤ R := by
    by_cases he : c = p
    · subst c
      simpa [units, intermediateUnits, r] using And.intro (hr n h) (hrR n h)
    · have hu := sBounds n c
      simpa only [units, intermediateUnits, ite_eq_right he] using And.intro hu.1 hu.2.1
  have hleUnits (n h : ℕ) (hh : h ≤ M n) (c : S) : s n c ≤ units n h c := by
    by_cases he : c = p
    · subst c
      simpa [units, intermediateUnits, hsp, r] using hrmono n hh
    · simp [units, intermediateUnits, he, s]
  have hbase : Tendsto b (freeFilter u) atTop := hb.mono_left u.property
  -- The ordinary radius tail excludes a time-zero visit at every intermediate level.
  let visit := fun n h j =>
    HiTwoDefsSpec.criticalCoordinateDistance p (RatdefsSpec.ratIterate f j x) ≤ ENNReal.ofReal (δ * r n h)
  let time := fun n h => max 1 ((firstVisitTime (visit n h)).untopD 1)
  have hnozero : ∀ᶠ n in freeFilter u, ∀ h, ¬ visit n h 0 := by
    have hxne : RatdefsSpec.ratIterate f 0 x ≠ p := by
      intro he
      apply havoid 0
      exact he.symm ▸ hpc
    have hdist : 0 < DiskSpec.sphericalDist (RatdefsSpec.ratIterate f 0 x) p := by
      let : MetricSpace S := sphericalSpace
      change 0 < sphericalDist (RatdefsSpec.ratIterate f 0 x) p
      rw [← sphericalSpace_dist]
      exact dist_pos.mpr hxne
    obtain ⟨N, hN⟩ := rdecay (DiskSpec.sphericalDist (RatdefsSpec.ratIterate f 0 x) p / δ) (div_pos hdist hδ)
    filter_upwards [tendsto_atTop.1 hbase N] with n hn h hv
    have hf := hN (b n + h) (hn.trans (Nat.le_add_right _ _)) p hpJ
    have hh := (entry_coordinate_le (mul_nonneg hδ.le (hr n h).le)).1 hv
    have ht' := Real.arctan_le_self (mul_nonneg hδ.le (hr n h).le)
    have hlt := (lt_div_iff₀ hδ).mp hf
    change r n h * δ < _ at hlt
    exact hlt.not_ge (by simpa only [mul_comm δ] using hh.trans ht')
  have htimes : ∀ᶠ n in freeFilter u, ∀ h ≤ M n,
      1 ≤ time n h ∧ time n h ≤ L n ∧
      firstVisitTime (visit n h) = (time n h : WithTop ℕ) := by
    filter_upwards [hfirst, hnozero] with n hn hzero h hh
    obtain ⟨_, _, hvis, _⟩ := hn
    have hit : visit n h (L n) := hvis.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        ((hsp n).le.trans (hrmono n hh)) hδ.le))
    let j := Nat.find (show ∃ j, visit n h j from ⟨L n, hit⟩)
    have hj : visit n h j := Nat.find_spec _
    have heq : firstVisitTime (visit n h) = (j : WithTop ℕ) :=
      (firstVisitTime_eq_coe _ _).2 ⟨hj, fun i hi => Nat.find_min _ hi⟩
    have hj₀ : 1 ≤ j := by
      by_contra! hjlt
      exact hzero h (by simpa [show j = 0 by omega] using hj)
    have htime : time n h = j := by
      change max 1 ((firstVisitTime (visit n h)).untopD 1) = j
      rw [heq]
      change max 1 j = j
      exact max_eq_right hj₀
    rw [htime]
    exact ⟨hj₀, Nat.find_min' _ hit, heq⟩
  have htimeM : ∀ᶠ n in freeFilter u, time n (M n) = L n := by
    filter_upwards [hfirst, htimes] with n hn htn
    obtain ⟨_, _, hv, hprev, _⟩ := hn
    have he : firstVisitTime (visit n (M n)) = (L n : WithTop ℕ) := by
      apply (firstVisitTime_eq_coe _ _).2
      exact ⟨by simpa only [visit, ← hsp n, s] using hv,
        fun j hj => not_le.mpr (by simpa only [visit, ← hsp n, s] using hprev j hj p hp)⟩
    exact WithTop.coe_injective ((htn _ le_rfl).2.2.symm.trans he)
  -- Apply the entry corollary to an arbitrary sequence of intermediate levels.
  have forChoice (h : ℕ → ℕ) (hh : ∀ n, h n ≤ M n) :
      ∃ B : ℝ, 8 ≤ B ∧ ∀ᶠ n in freeFilter u, ∃ I : S → S,
        StrongWitness f x p (r n (h n)) (units n (h n)) B (time n (h n)) I := by
    let j := fun n => b n + h n
    choose i hi using fun n => hsep.2 p (j n)
    let hist : ℕ → LevelHistory f := fun n =>
      { seed := H (i n)
        admissible := (hH.2 (i n)).1
        base := j n
        length := time n (h n)
        length_pos := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
        source := x
        source_mem_julia := hx
        source_mem_level := by
          change RatdefsSpec.ratIterate f (j n + time n (h n)) x ∉ H (i n)
          exact fun hm => disjoint_left.mp ((hH.2 (i n)).2 x (mem_insert _ _) )
            hm (mem_range_self _) }
    let data : LevelHistorySequence f u :=
      { history := hist
        base_tendsto := tendsto_atTop.2 fun N =>
          (tendsto_atTop.1 hbase N).mono fun n hn => hn.trans (Nat.le_add_right _ _)
        uniform_thickness := by
          have hs : (range fun v : ℕ × ℕ => levelDomain f (H (i v.1)) v.2) ⊆
              range fun v : Fin 2 × ℕ => twoLevelDomain f H v.1 v.2 := by
            rintro U ⟨v, rfl⟩
            exact ⟨(i v.1, v.2), rfl⟩
          obtain ⟨⟨τ, hτ, htτ⟩, l, w, hl, hw, hcomp⟩ := thick
          exact ⟨⟨τ, hτ, fun U hU => htτ U (hs hU)⟩, l, w, hl, hw,
            fun U hU => hcomp U (hs hU)⟩
        uniform_decay := fun ε hε => by
          obtain ⟨N, hN⟩ := decay ε hε
          exact ⟨N, fun n j hj => hN (i n) j hj⟩ }
    let m : ℕ → HistoryCutoffs f := fun n c => (cut n c.val : ℕ∞)
    let us : ℕ → HistoryUnits f := fun n c => ⟨units n (h n) c.val,
      (hUnits n (h n) c.val).1⟩
    have late : HasTransferCutoffs data m us := by
      refine ⟨R, hR, Eventually.of_forall fun n => ⟨fun c => (hUnits n (h n) _).2, ?_⟩⟩
      intro c l hl
      have he : l = cut n c.val := (WithTop.coe_injective hl).symm
      subst l
      have hbnd := (sBounds n c.val).2.2 (i n)
      exact ((levelRadius_decay f (H (i n)) (hH.2 (i n)).1).1 c.val
        (show b n + cut n c.val ≤ j n + cut n c.val by dsimp [j]; omega)).trans
          (hbnd.trans (hleUnits n _ (hh n) _))
    have target : HasTransferTarget data (k p) (phase p) p (fun n => r n (h n)) α := by
      have hCp : 0 < C := by linarith
      refine ⟨1 / C, C, Eventually.of_forall fun n => ?_⟩
      have hs := hsafe (k p) (phase p) p hkp (i n) (j n) (hi n)
      have hs' (y : S) (hy : y ∈ A (k p) (phase p) p (r n (h n)) ''
          Metric.closedBall 0 (4 * α)) := by
        apply hs y
        obtain ⟨w, hw, rfl⟩ := hy
        exact ⟨w, Metric.closedBall_subset_closedBall (by linarith) hw, rfl⟩
      have hpDisk : p ∈ A (k p) (phase p) p (r n (h n)) '' Metric.closedBall 0 (4 * α) := by
        refine ⟨0, Metric.mem_closedBall_self (by positivity), ?_⟩
        simpa only [DiskSpec.A, mul_zero] using rotationAt_center (k p) (phase p) p hkp
      obtain ⟨_, hl, hu, _⟩ := hs' p hpDisk
      have cmp (y : S) (hy : y ∈ A (k p) (phase p) p (r n (h n)) ''
          Metric.closedBall 0 (4 * α)) := hs' y hy
      refine ⟨hpc, hpJ, hkp, hr n _, hα, by positivity, hCp, ?_, hu, ?_, ?_⟩
      · change (1 / C) * r n (h n) ≤ HiTwoDefsSpec.twoLevelRadius f H (i n) (j n) p
        simpa only [one_div, div_eq_inv_mul, mul_one] using hl
      · exact fun y hy => (cmp y hy).1
      · intro y hy
        obtain ⟨_, hl', hu', _⟩ := cmp y hy
        refine ⟨?_, hu'⟩
        change (1 / C) * r n (h n) ≤ HiTwoDefsSpec.twoLevelRadius f H (i n) (j n) y
        simpa only [one_div, div_eq_inv_mul, mul_one] using hl'
    have early : HasEarlyCriticalDiskExclusion u m (fun n => A (k p) (phase p) p (r n (h n))) α := by
      refine Eventually.of_forall fun n c l hl hlt => ?_
      have hc := (firstEntry_avoidance f x H u b n (D n) lam t
        c.val c.property l hl (WithTop.coe_lt_coe.mp hlt) p hpP)
      rintro ⟨w, hw, he⟩
      rw [← he] at hc
      have hchart : HiTwoDefsSpec.criticalCoordinateDistance p
          (A (k p) (phase p) p (r n (h n)) w) = _ :=
        entry_coordinate_chart (k p) (phase p) hkp (hr n _) w
      dsimp only at hc
      rw [hchart] at hc
      have hw' : ‖w‖ < α := by simpa [DiskSpec.disk] using hw
      apply hc.not_ge
      apply ENNReal.ofReal_le_ofReal
      calc
        r n (h n) * ‖w‖ ≤ r n (h n) * α :=
          mul_le_mul_of_nonneg_left hw'.le (hr n _).le
        _ ≤ r n 0 * α := mul_le_mul_of_nonneg_right (hrmono n (Nat.zero_le _)) hα.le
        _ ≤ lam * t p * HiTwoDefsSpec.maxLevelRadius f H (b n) p := by
          simpa [r, mul_comm] using mul_le_mul_of_nonneg_left hαlam.le (hr n 0).le
    have lands : ∀ᶠ n in freeFilter u, ∃ w : ℂ,
        A (k p) (phase p) p (r n (h n)) w = (data.history n).mark 0 ∧ ‖w‖ ≤ δ := by
      filter_upwards [htimes] with n hn
      have hit := ((firstVisitTime_eq_coe _ _).1 (hn _ (hh n)).2.2).1
      exact entry_chart_of_visit (k p) (phase p) hkp (hr n _) hδ.le hit
    let w : ℕ → ℂ := fun n => if h : ∃ w : ℂ,
        A (k p) (phase p) p (r n (h n)) w = (data.history n).mark 0 ∧ ‖w‖ ≤ δ
      then Classical.choose h else 0
    have hw : ∀ᶠ n in freeFilter u,
        A (k p) (phase p) p (r n (h n)) (w n) = (data.history n).mark 0 ∧ ‖w n‖ ≤ δ :=
      lands.mono fun n hn => by simpa only [w, dite_eq_left hn] using Classical.choose_spec hn
    have hwball : Metric.closedBall (0 : ℂ) δ ∈ (u.val.map w : Ultrafilter ℂ) := by
      exact hw.mono fun n hn => by simpa using hn.2
    obtain ⟨ζ, hζ, hwlim⟩ := (isCompact_closedBall (0 : ℂ) δ).ultrafilter_le_nhds'
      (u.val.map w) hwball
    have hζdisk : ζ ∈ disk 0 α := by
      exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hζ).trans_lt hαδ)
    have source : ScaleIsBigO (freeFilter u)
        (fun n => DiskSpec.sphericalDist (data.history n).source x)
        (fun n => (data.history n).radius (Fin.last (data.history n).length)) := by
      constructor
      · refine Eventually.of_forall fun n => ?_
        have hpRadius := (levelRadius_pos_and_bounded f (H (i n)) (hH.2 (i n)).1).1
          _ _ (hist n).source_mem_level
        change 0 < CoverdefsSpec.coveringRadius
          (historyLevel f (H (i n)) (j n) (time n (h n)))
          (RatdefsSpec.ratIterate f (time n (h n) - time n (h n)) x)
        rw [Nat.sub_self]
        exact hpRadius
      · have he : DiskSpec.sphericalDist x x = 0 := by
          let : MetricSpace S := sphericalSpace
          change sphericalDist x x = 0
          rw [← sphericalSpace_dist, dist_self]
        simpa [data, hist, he] using
          (Asymptotics.isBigO_zero (l := freeFilter u)
            (g := fun n => (data.history n).radius (Fin.last (data.history n).length))
            (E' := ℝ))
    -- Use the small-argument arctangent bound uniformly over the bounded units.
    let η := min δ (1 / R)
    let γ := min (η / 2) (ε / R)
    have hη : 0 < η := lt_min hδ (by positivity)
    have hγ : 0 < γ := lt_min (by positivity) (by positivity)
    have earlier : ∀ᶠ n in freeFilter u, ∀ l : Fin ((data.history n).length + 1),
        1 ≤ l.val → ∀ c : HistoryCriticalPoint f,
          γ * (us n c).val ≤ DiskSpec.sphericalDist ((data.history n).mark l) c.val := by
      filter_upwards [hfirst, htimes] with n hn htn l hl c
      let J := time n (h n) - l.val
      have hJ : J < time n (h n) := by
        have := (htn _ (hh n)).1
        dsimp [J]
        omega
      have hJL := hJ.trans_le (htn _ (hh n)).2.1
      obtain ⟨_, hQ, _, hprev, _⟩ := hn
      have hQJ : (J : WithTop ℕ) < badFirstVisit f x H u b a n :=
        (WithTop.coe_lt_coe.mpr hJL).trans hQ
      have hnR := (hUnits n (h n) c.val).2
      have hnpos := (hUnits n (h n) c.val).1
      change γ * units n (h n) c.val ≤ DiskSpec.sphericalDist (RatdefsSpec.ratIterate f J x) c.val
      by_cases hcP : c.val ∈ HiActiveDefsSpec.activeCriticalSet f x
      · have hcBound : ENNReal.ofReal (δ * units n (h n) c.val) <
            HiTwoDefsSpec.criticalCoordinateDistance c.val (RatdefsSpec.ratIterate f J x) := by
          by_cases he : c.val = p
          · have hmin := ((firstVisitTime_eq_coe _ _).1 (htn _ (hh n)).2.2).2 J hJ
            simpa only [visit, he, units, intermediateUnits, r, ite_true] using
              (lt_of_not_ge hmin)
          · have heq : units n (h n) c.val = s n c.val := by simp [units, intermediateUnits, he, s]
            rw [heq]
            by_cases hcG : c.val ∈ firstEntryGood f x H u b
            · exact hprev J hJL c.val hcG
            · have hcB : c.val ∈ firstEntryBad f x H u b := ⟨hcP, hcG⟩
              have hzero : cut n c.val = 0 := by simp [cut, firstEntryCutoff, HiTestsSpec.firstEntryCutoff, hcG]
              have hunit : s n c.val = HiTwoDefsSpec.maxLevelRadius f H (b n) c.val := by
                unfold s HiTestsSpec.firstEntryUnit
                rw [ite_eq_left hcP]
                change HiTwoDefsSpec.maxLevelRadius f H (b n + cut n c.val) c.val = _
                rw [hzero, Nat.add_zero]
              rw [hunit]
              have hbvisit : ENNReal.ofReal (a * HiTwoDefsSpec.maxLevelRadius f H (b n) c.val) <
                  HiTwoDefsSpec.criticalCoordinateDistance c.val (RatdefsSpec.ratIterate f J x) := by
                apply lt_of_not_ge
                intro hv
                exact hQJ.not_ge (firstVisitTime_le_of_visit
                  (show ∃ q ∈ firstEntryBad f x H u b,
                    HiTwoDefsSpec.criticalCoordinateDistance q (RatdefsSpec.ratIterate f J x) ≤
                      ENNReal.ofReal (a * HiTwoDefsSpec.maxLevelRadius f H (b n) q) from ⟨c.val, hcB, hv⟩))
              exact (ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_right hδa.le (rpos c.val _).le)).trans_lt hbvisit
        have hlower : Real.arctan (δ * units n (h n) c.val) <
            DiskSpec.sphericalDist (RatdefsSpec.ratIterate f J x) c.val :=
          lt_of_not_ge fun hh' => hcBound.not_ge
            ((entry_coordinate_le (mul_nonneg hδ.le hnpos.le)).2 hh')
        have hsmall : η * units n (h n) c.val ≤ 1 := calc
          _ ≤ (1 / R) * R := mul_le_mul (min_le_right _ _) hnR hnpos.le (by positivity)
          _ = 1 := by field_simp
        calc
          _ ≤ (η * units n (h n) c.val) / 2 := by
            have hle := mul_le_mul_of_nonneg_right (min_le_left (η / 2) (ε / R)) hnpos.le
            linarith
          _ ≤ Real.arctan (η * units n (h n) c.val) :=
            half_le_arctan (mul_nonneg hη.le hnpos.le) hsmall
          _ ≤ _ := (Real.arctan_le_arctan_iff.mpr
            (mul_le_mul_of_nonneg_right (min_le_left _ _) hnpos.le)).trans hlower.le
      · calc
          _ ≤ (ε / R) * R :=
            mul_le_mul (min_le_right _ _) hnR hnpos.le (by positivity)
          _ = ε := by field_simp
          _ ≤ _ := hsepOrbit J c.val ⟨c.property, hcP⟩
    obtain ⟨_, _, B, hB, hW⟩ := entry hd data μ kStar (k p) (phase p) x p aμ
      (fun n => r n (h n)) α m us w ζ hμ hLeb haμ late target early
      (hw.mono fun _ hn => hn.1) hwlim hζdisk source γ hγ earlier
    refine ⟨B, hB, hW.mono ?_⟩
    rintro n ⟨I, hI⟩
    refine ⟨I, hI.1, ?_, ?_⟩
    · intro c hc
      exact (hUnits n (h n) c).1
    · intro l hl c hc
      simpa only [dite_eq_left hc] using hI.2.2 l hl c hc
  -- Maximize the least admissible constant while retaining the prescribed time.
  let choices := fun n => Finset.range (M n + 1)
  obtain ⟨B, hB, hW⟩ := uniformAdmissible_of_choices u choices
    (fun n h B => ∃ I, StrongWitness f x p (r n h) (units n h) B (time n h) I)
    (fun n => ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ _)⟩)
    (fun n h B B' hBB' ⟨I, hI⟩ => ⟨I, strongWitnessMono hI hBB'⟩)
    (fun h hh => forChoice h (fun n => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hh n))))
  let c := min c₀ 1
  have hc : 0 < c := lt_min hc₀ zero_lt_one
  have hc₁ : c ≤ 1 := min_le_right _ _
  have hB' : B ≤ B / c := by
    apply (le_div_iff₀ hc).2
    exact mul_le_of_le_one_right (by linarith) hc₁
  refine ⟨p, q, L, z, ϖ, γorbit, B / c, hp, hq, hz, hϖ, hγorbit, hB.trans hB', ?_⟩
  filter_upwards [hfirst, htimes, htimeM, hW] with n hn htn hMn hWn
  obtain ⟨hL, hQ, hvisit, hprev, hM₀, hMD, hhit, hland, hzn, hγn⟩ := hn
  have hW' (h : ℕ) (hh : h ≤ M n) :=
    hWn h (Finset.mem_range.2 (Nat.lt_succ_iff.mpr hh))
  refine ⟨hL, hQ, hvisit, hprev, hM₀, hMD, hhit, hland, hzn, hγn, ?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨I, hI⟩ := hW' h hh
    obtain ⟨h₀, h₁, ht⟩ := htn h hh
    exact ⟨_, I, h₀, h₁, ht, strongWitnessMono hI hB'⟩
  · obtain ⟨I, hI⟩ := hW' (M n) le_rfl
    have he : units n (M n) = s n := by
      funext z
      by_cases hz : z = p
      · subst z
        exact (show units n (M n) p = r n (M n) by simp [units, intermediateUnits, r]).trans
          (hsp n).symm
      · simp [units, intermediateUnits, hz, s]
    rw [he, ← hsp n, hMn] at hI
    exact ⟨I, strongWitnessMono hI hB'⟩
  · intro v hv₀ hv₁
    apply entry_interpolate hc hc₁ (hr n) _ _ ((hsp n).ge.trans hv₀)
      (by simpa [r] using hv₁)
    · intro h
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hr n h).le).trans
        (by simpa only [r, Nat.add_assoc] using hstep p (b n + h))
    · intro h hh
      obtain ⟨I, hI⟩ := hW' h hh
      exact ⟨_, I, hI.1⟩

end YeChenII

theorem _root_.«YeChenII».«firstEntryIntermediate» : _root_.«YeChenII».«HiIntermediateSpec».«firstEntryIntermediate_type» :=
  @_root_.«YeChenII».«firstEntryIntermediate_conditional» (@_root_.«YeChenII».«firstEntryFirstVisit») (@_root_.«YeChenII».«historyEntryWitness»)
