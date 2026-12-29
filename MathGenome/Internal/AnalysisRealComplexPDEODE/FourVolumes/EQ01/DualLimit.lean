import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.DualLimit
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Topology
open scoped ENNReal
namespace FourVolumes.EQ01
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℝ≥0∞} [Fact (1 ≤ q)]

omit [Fact (1 ≤ q)] in
private lemma norm_power (hq : q ≠ 0) (ht : q ≠ ∞) (f : Lp ℝ q μ) :
    ‖f‖ ^ q.toReal = ∫ x, ‖f x‖ ^ q.toReal ∂μ := by
  have h : 0 ≤ ∫ x, ‖f x‖ ^ q.toReal ∂μ :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm hq ht,
    ENNReal.toReal_ofReal (Real.rpow_nonneg h _),
    Real.rpow_inv_rpow h (ENNReal.toReal_pos hq ht).ne']

-- The excess above the moving term is dominated by a fixed integrable function.
omit [Fact (1 ≤ q)] in
private lemma eventual_increment (hq : q ≠ 0) (ht : q ≠ ∞)
    (g : ℕ → Lp ℝ q μ) (hg : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 0))
    (f : Lp ℝ q μ) :
    ∀ᶠ n in atTop, ‖f + g n‖ ^ q.toReal ≤
      ‖f‖ ^ q.toReal + 1 + (2 : ℝ) ^ q.toReal * ‖g n‖ ^ q.toReal := by
  let p := q.toReal
  have hp : 0 < p := ENNReal.toReal_pos hq ht
  let A (v : Lp ℝ q μ) := fun x => ‖v x‖ ^ p
  let B (v : Lp ℝ q μ) := fun x => (2 : ℝ) ^ p * A v x
  let D (n : ℕ) := fun x => max (A (f + g n) x - B (g n) x) 0
  have ia (v : Lp ℝ q μ) : Integrable (A v) μ :=
    (Lp.memLp v).integrable_norm_rpow hq ht
  have ib (v : Lp ℝ q μ) : Integrable (B v) μ := (ia v).const_mul _
  have id' (n : ℕ) : Integrable (D n) μ :=
    ((ia _).sub (ib (g n))).sup (integrable_zero _ _ _)
  have lim : Tendsto (fun n => ∫ x, D n x ∂μ) atTop (𝓝 (∫ x, A f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (B f)
      (fun n => (id' n).aestronglyMeasurable) (ib f) ?_ ?_
    · intro n
      filter_upwards [Lp.coeFn_add f (g n)] with x hx
      simp only [D, B, A, hx, Pi.add_apply, Real.norm_eq_abs]
      rw [abs_of_nonneg (le_max_right _ _)]
      have step : |f x + g n x| ≤ |f x| + |g n x| := abs_add_le _ _
      rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg _),
          ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg _)]
      refine max_le ?_ (by positivity)
      rcases le_total |f x| |g n x| with h | h
      · exact (sub_nonpos.mpr (Real.rpow_le_rpow (abs_nonneg _) (by linarith) hp.le)).trans
          (by positivity)
      · exact (sub_le_self _ (by positivity)).trans
          (Real.rpow_le_rpow (abs_nonneg _) (by linarith) hp.le)
    · filter_upwards [hg, ae_all_iff.mpr (fun n => Lp.coeFn_add f (g n))] with x hx he
      have t := (((tendsto_const_nhds (x := f x)).add hx).norm.rpow_const
        (Or.inr hp.le) |>.sub ((hx.norm.rpow_const (Or.inr hp.le)).const_mul ((2 : ℝ)^p))).max
          (tendsto_const_nhds (x := (0 : ℝ)))
      simp only [D, B, A, he, Pi.add_apply]
      simpa only [add_zero, norm_zero, Real.zero_rpow hp.ne', mul_zero, sub_zero,
        max_eq_left (Real.rpow_nonneg (norm_nonneg _) _)] using t
  filter_upwards [lim.eventually (gt_mem_nhds (lt_add_one _))] with n hn
  rw [norm_power hq ht, norm_power hq ht f, norm_power hq ht (g n)]
  calc
    _ ≤ ∫ x, D n x + B (g n) x ∂μ :=
      integral_mono (ia _) ((id' n).add (ib _)) fun x =>
        sub_le_iff_le_add.mp (le_max_left _ _)
    _ ≤ _ := by
      rw [integral_add (id' n) (ib _)]
      unfold B
      rw [integral_const_mul]
      exact add_le_add_left hn.le _

private lemma eventually_below (hq : 1 < q) (ht : q ≠ ∞)
    (g : ℕ → Lp ℝ q μ) {C : ℝ} (hb : ∀ n, ‖g n‖ ≤ C)
    (hg : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 0))
    (L : Lp ℝ q μ →L[ℝ] ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, L (g n) < ε := by
  let p := q.toReal
  have hp : 1 < p := by
    simpa [p] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ht).mpr hq
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  let K := 1 + (2 : ℝ) ^ p * C ^ p
  by_contra h
  have bad : ∃ᶠ n in atTop, ε ≤ L (g n) := by
    exact fun hn => h (hn.mono fun _ hi => lt_of_not_ge hi)
  have sums (m : ℕ) : ∃ f : Lp ℝ q μ, (m : ℝ) * ε ≤ L f ∧ ‖f‖ ^ p ≤ (m : ℝ) * K := by
    induction m with
    | zero => exact ⟨0, by simp, by simp [Real.zero_rpow hp0.ne']⟩
    | succ m ih =>
      obtain ⟨f, hf, hnorm⟩ := ih
      obtain ⟨n, hn, hs⟩ := (bad.and_eventually
        (eventual_increment (lt_trans zero_lt_one hq).ne' ht g hg f)).exists
      refine ⟨f + g n, ?_, ?_⟩
      · rw [map_add, Nat.cast_succ, add_mul, one_mul]
        exact add_le_add hf hn
      · rw [Nat.cast_succ, add_mul, one_mul]
        refine hs.trans ?_
        rw [add_assoc]
        exact add_le_add hnorm (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hb n) hp0.le) (by positivity)))
  have growth : Tendsto (fun m : ℕ => (m : ℝ) ^ (p - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hp)).comp tendsto_natCast_atTop_atTop
  obtain ⟨m, hm, hm'⟩ := ((growth.eventually (eventually_gt_atTop (‖L‖ ^ p * K / ε ^ p))).and
    (eventually_gt_atTop 0)).exists
  have hpos : 0 < (m : ℝ) := by exact_mod_cast hm'
  obtain ⟨f, hf, hnorm⟩ := sums m
  have bound := hf.trans ((le_abs_self _).trans (L.le_opNorm f))
  have hpw := Real.rpow_le_rpow (by positivity) bound hp0.le
  rw [Real.mul_rpow hpos.le he.le, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at hpw
  have upper := hpw.trans (mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg (norm_nonneg _) p))
  change ‖L‖ ^ p * K / ε ^ p < (m : ℝ) ^ (p - 1) at hm
  rw [Real.rpow_sub_one hpos.ne'] at hm
  exact (not_lt_of_ge (upper.trans_eq (by rw [← mul_assoc, mul_right_comm]))) ((div_lt_div_iff₀
    (Real.rpow_pos_of_pos he p) hpos).mp hm)

theorem dualLimit :
  ∀ {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (_ : 1 < q) (_ : q ≠ ∞)
    {v : ℕ → α → ℝ} {u : α → ℝ} (hv : ∀ n, MemLp (v n) q μ)
    {M : ℝ} (_ : ∀ n, ‖(hv n).toLp (v n)‖ ≤ M)
    (_ : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (u x))),
    ∃ hu : MemLp u q μ, ‖hu.toLp u‖ ≤ M ∧
      ∀ L : Lp ℝ q μ →L[ℝ] ℝ,
        Tendsto (fun n => L ((hv n).toLp (v n))) atTop (𝓝 (L (hu.toLp u))) := by
  intro α _ μ _ q _ hq ht v u hv M hM hlim
  have huMeas := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hv n).aestronglyMeasurable) hlim
  have huBound : eLpNorm u q μ ≤ ENNReal.ofReal M := by
    refine Lp.eLpNorm_le_of_ae_tendsto (f := v) (Eventually.of_forall fun n => ?_)
      (fun n => (hv n).aestronglyMeasurable) huMeas hlim
    have hn := hM n
    rw [Lp.norm_toLp] at hn
    exact (ENNReal.ofReal_toReal (hv n).eLpNorm_ne_top).symm.le.trans (ENNReal.ofReal_le_ofReal hn)
  have hu : MemLp u q μ := memLp_iff.mpr (huBound.trans_lt ENNReal.ofReal_lt_top)
  have huM : ‖hu.toLp u‖ ≤ M := by
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal ((norm_nonneg _).trans (hM 0)) huBound
  refine ⟨hu, huM, fun L => ?_⟩
  let g (n : ℕ) := (hv n).toLp (v n) - hu.toLp u
  have hb (n : ℕ) : ‖g n‖ ≤ M + M := (norm_sub_le _ _).trans (add_le_add (hM n) huM)
  have hg : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 0) := by
    filter_upwards [hlim, hu.coeFn_toLp, ae_all_iff.mpr (fun n => (hv n).coeFn_toLp),
      ae_all_iff.mpr (fun n => Lp.coeFn_sub ((hv n).toLp (v n)) (hu.toLp u))]
      with x hx hux hvx hs
    simp only [g, hs, Pi.sub_apply, hvx, hux]
    simpa using hx.sub (tendsto_const_nhds (x := u x))
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [eventually_below hq ht g hb hg L he,
    eventually_below hq ht g hb hg (-L) he] with n hn hl
  rw [Real.dist_eq, ← map_sub, abs_lt]
  exact ⟨neg_lt.mp hl, hn⟩

end FourVolumes.EQ01
