import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiTargetMargin
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiTargetDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiShiftCut
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRatios
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Chart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

open Filter
open scoped Topology

namespace YeChenII

private theorem arctan_margin {α β r : ℝ}
    (hβ : 0 ≤ β) (hβα : β < α) (hr : 0 < r) (hr₁ : r ≤ 1) :
    ((α - β) / (1 + α ^ 2)) * r ≤
      Real.arctan (r * α) - Real.arctan (r * β) := by
  have hab : r * β < r * α := mul_lt_mul_of_pos_left hβα hr
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope Real.arctan hab
    Real.continuous_arctan.continuousOn Real.differentiable_arctan.differentiableOn
  have hα : 0 < α := hβ.trans_lt hβα
  have ht₀ : 0 ≤ t := (mul_nonneg hr.le hβ).trans ht.1.le
  have htα : t ≤ α := ht.2.le.trans (mul_le_of_le_one_left hα.le hr₁)
  have hs : t ^ 2 ≤ α ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr htα) (add_nonneg hα.le ht₀)]
  have hinv : 1 / (1 + α ^ 2) ≤ 1 / (1 + t ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (add_le_add_right hs 1)
  rw [(Real.hasDerivAt_arctan t).deriv] at he
  rw [he] at hinv
  have hmul := (le_div_iff₀ (sub_pos.mpr hab)).mp hinv
  calc
    ((α - β) / (1 + α ^ 2)) * r = 1 / (1 + α ^ 2) * (r * α - r * β) := by ring
    _ ≤ _ := hmul

theorem transferTargetMargin : HiTargetMarginSpec.transferTargetMargin_type := by
  intro d f u data coord phase q r α m y z ζ htarget hearly hchart hz hζ
  have hζα : ‖ζ‖ < α := by
    simpa only [DiskSpec.disk, Metric.mem_ball, dist_zero_right] using hζ
  obtain ⟨β, hζβ, hβα⟩ := exists_between hζα
  have hβ : 0 < β := (norm_nonneg _).trans_lt hζβ
  have hzβ : ∀ᶠ n in LimitSpec.freeFilter u, ‖z n‖ < β :=
    ((continuous_norm.tendsto ζ).comp hz).eventually (gt_mem_nhds hζβ)
  obtain ⟨lower, upper, ht⟩ := htarget
  let : (LimitSpec.freeFilter u).NeBot := inferInstanceAs (NeBot u.val.toFilter)
  obtain ⟨n₀, hn₀⟩ := ht.exists
  have hl := hn₀.2.2.2.2.2.1
  have hu := hn₀.2.2.2.2.2.2.1
  have hη : 0 < (α - β) / (1 + α ^ 2) := div_pos (sub_pos.mpr hβα) (by positivity)
  obtain ⟨k₀, hk₀⟩ := data.uniform_decay lower hl
  have hbase : ∀ᶠ n in LimitSpec.freeFilter u, k₀ ≤ (data.history n).base :=
    data.base_tendsto.eventually (eventually_ge_atTop k₀)
  refine ⟨lower, upper, (α - β) / (1 + α ^ 2), hl, hu, hη, ?_⟩
  filter_upwards [ht, hearly, hchart, hzβ, hbase] with n htn hen hzn hznβ hbn
  rcases htn with ⟨_, hqJ, hqcoord, hr, hα, _, _, hqlo, _, hsub, hbounds⟩
  have hr₁ : r n ≤ 1 := by
    have hdec := hk₀ n (data.history n).base hbn q hqJ
    change |CoverdefsSpec.coveringRadius ((data.history n).level 0) q| < lower at hdec
    have hlt : lower * r n < lower := hqlo.trans_lt ((le_abs_self _).trans_lt hdec)
    exact le_of_lt (lt_of_mul_lt_mul_left (by simpa using hlt : lower * r n < lower * 1) hl.le)
  have hymem : y n ∈ DiskSpec.A coord phase q (r n) '' Metric.closedBall (0 : ℂ) (4 * α) := by
    refine ⟨z n, ?_, hzn⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  obtain ⟨hylo, hyhi⟩ := hbounds (y n) hymem
  refine ⟨hr, hsub hymem, hylo, hyhi, ?_⟩
  intro c i hi him
  have hradial : DiskSpec.A coord phase q (r n) '' DiskSpec.disk 0 α =
      DiskSpec.sphericalDisk q (Real.arctan (r n * α)) := by
    have hm := physicalChart_disk coord phase q hqcoord (r n) hr
      (Real.arctan (r n * α))
      (Real.arctan_nonneg.mpr (mul_nonneg hr.le hα.le)) (Real.arctan_lt_pi_div_two _)
    rwa [Real.tan_arctan, mul_div_cancel_left₀ _ hr.ne'] at hm
  have hdistc : Real.arctan (r n * α) ≤
      DiskSpec.sphericalDist q (RatdefsSpec.ratIterate f i c.val) := by
    have hc := hen c i hi him
    rw [hradial] at hc
    exact le_of_not_gt hc
  have hdisty : DiskSpec.sphericalDist q (y n) ≤ Real.arctan (r n * β) := by
    rw [← hzn, physicalChart_dist coord phase q hqcoord (r n) hr]
    exact Real.arctan_strictMono.monotone (mul_le_mul_of_nonneg_left hznβ.le hr.le)
  obtain ⟨metric, _, hmetric, _⟩ := sphericalMetric
  let : MetricSpace DiskSpec.S := metric
  have htri := dist_triangle q (y n) (RatdefsSpec.ratIterate f i c.val)
  rw [dist_comm (y n) (RatdefsSpec.ratIterate f i c.val)] at htri
  simp only [hmetric] at htri
  linarith [arctan_margin hβ.le hβα hr hr₁]

theorem transferTargetHistoryClearance :
    HiTargetMarginSpec.transferTargetHistoryClearance_type := by
  intro d f u data coord phase q r α m s y z ζ htarget hcut hearly hchart hz hζ γ hγ
  obtain ⟨_, upper, η, _, hu, hη, hmargin⟩ :=
    transferTargetMargin data coord phase q r α m y z ζ htarget hearly hchart hz hζ
  obtain ⟨_, _, hcuts⟩ := hcut
  refine ⟨η / upper, div_pos hη hu, ?_⟩
  filter_upwards [hmargin, hcuts] with n hmn hcn
  obtain ⟨_, _, _, hup, hem⟩ := hmn
  intro N h hy hsep
  have hclear : HistorySpec.HasHistoryClearance h (η / upper) γ (m n) (s n) := by
    refine ⟨div_pos hη hu, hγ, ?_⟩
    intro i hi c
    constructor
    · intro him
      change (η / upper) * CoverdefsSpec.coveringRadius ((data.history n).level 0) (h.mark 0) ≤ _
      rw [hy]
      calc
        _ ≤ (η / upper) * (upper * r n) :=
          mul_le_mul_of_nonneg_left hup (div_nonneg hη.le hu.le)
        _ = η * r n := by field_simp
        _ ≤ _ := hem c i.val hi him
    · intro him
      exact ⟨hsep i hi c, historyCutoffBounds h.system (m n) (s n) hcn.2 c i.val him⟩
  have hthick :
      Set.range ((data.history n).level) ⊆
        Set.range (fun p : ℕ × ℕ => LeveldefsSpec.levelDomain f (data.history p.1).seed p.2) := by
    rintro U ⟨i, rfl⟩
    exact ⟨(n, (data.history n).base + i), rfl⟩
  obtain ⟨_, _, hratios⟩ := historyWidthRatios f _ data.uniform_thickness
    (η / upper) γ (div_pos hη hu) hγ
  obtain ⟨hpos, hratio⟩ := hratios h hthick (m n) (s n) hclear
  have hanti : Antitone (HistorySpec.historyWidth h) :=
    Fin.antitone_iff_succ_le.mpr fun i =>
      (div_le_one (hpos i.castSucc)).mp (hratio i).2
  refine ⟨hclear, hpos (Fin.last N), ?_⟩
  calc
    _ ≤ HistorySpec.historyWidth h 0 := hanti (Fin.le_last 0)
    _ = HistorySpec.historyRadius h 0 := historyWidth_zero h
    _ = _ := by
      change CoverdefsSpec.coveringRadius ((data.history n).level 0) (h.mark 0) = _
      rw [hy]

end YeChenII
