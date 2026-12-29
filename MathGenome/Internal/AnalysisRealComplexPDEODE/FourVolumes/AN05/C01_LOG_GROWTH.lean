import Mathlib.MeasureTheory.Group.LIntegral
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C01_LOG_GROWTH
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.LogPSH
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.RadialMeans

noncomputable section
open Filter Topology MeasureTheory Set
open scoped ENNReal
namespace FourVolumes.AN05
open Radial
variable {m : ℕ}

private lemma scaledMean {W : Set (Cn m)} {b : ℕ → Cn m → ℂ} {j : ℕ}
    (hw : IsOpen W) (hj : 0 < j) (hb : HolomorphicOn (b j) W)
    {y : Cn m} {r M : ℝ} (hr : 0 < r) (hd : euclideanClosedBall y r ⊆ W)
    (hm : ∀ z ∈ euclideanClosedBall y r, normalizedLog b j z ≤ M) :
    loss (ballLaw m) (normalizedLog b j) y M r ≤
      ((M : EReal) - normalizedLog b j y).toENNReal * ballLaw m univ := by
  let u := fun z => ENNReal.log (ENNReal.ofReal ‖b j z‖)
  have hj' : (j : ℝ) ≠ 0 := by positivity
  have hM : ∀ z ∈ euclideanClosedBall y r, u z ≤ (↑((j : ℝ) * M) : EReal) := by
    intro z hz
    have h := mul_le_mul_of_nonneg_left (hm z hz)
      (show (0 : EReal) ≤ ↑(j : ℝ) by exact_mod_cast (Nat.cast_nonneg j : (0 : ℝ) ≤ j))
    rw [normalizedLog, ← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hj',
      EReal.coe_one, one_mul, ← EReal.coe_mul] at h
    exact h
  have h := (meanBounds (logPSH hw hb) hr.le hd).2 _ hM (ballLaw m)
    (.inr (.inl rfl)) (show (0 : ℝ) ∈ Icc 0 r from ⟨le_rfl,hr.le⟩) ⟨hr.le,le_rfl⟩ hr.le
  have eq (z : Cn m) : ((M : EReal) - normalizedLog b j z).toENNReal =
      ENNReal.ofReal (j : ℝ)⁻¹ * ((↑((j : ℝ) * M) : EReal) - u z).toENNReal := by
    have hn : (0 : EReal) ≤ ↑(j : ℝ)⁻¹ := EReal.coe_nonneg.mpr (by positivity)
    rw [← EReal.real_coe_toENNReal, ← EReal.toENNReal_mul hn,
      EReal.mul_sub_of_nonneg_of_ne_top hn (EReal.coe_ne_top _),
      ← EReal.coe_mul, inv_mul_cancel_left₀ hj']
    rfl
  unfold loss
  simp_rw [eq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  simpa [loss, u] using h

private lemma movingFatou (u : ℕ → Cn m → EReal) (hu : ∀ j, Measurable (u j))
    (a : Cn m) {r c d : ℝ} (hr : 0 < r) (hcd : c < d) (M : ℝ)
    (hp : ∀ z ∈ euclideanClosedBall a r, limsup (fun j => u j z) atTop ≤ (c : EReal)) :
    ENNReal.ofReal (M - d) * ballLaw m univ ≤
      liminf (fun p : ℕ × Cn m => loss (ballLaw m) (u p.1) p.2 M r) (atTop ×ˢ 𝓝 a) := by
  let B := euclideanBall (0 : Cn m) 1
  let L : Filter (ℕ × Cn m) := atTop ×ˢ 𝓝 a
  let shift := fun y : Cn m => r⁻¹ • (a - y)
  let G := fun (p : ℕ × Cn m) => B.indicator
    (fun t => ((M : EReal) - u p.1 (p.2 + r • t)).toENNReal)
  let F := fun (p : ℕ × Cn m) (x : Cn m) => G p (shift p.2 + x)
  have hF (p) : Measurable (F p) := by
    have hG : Measurable (G p) :=
      ((measurable_const.sub ((hu p.1).comp
        (show Continuous (fun t : Cn m => p.2 + r • t) by fun_prop).measurable)).ereal_toENNReal).indicator ballMeas
    exact hG.comp (measurable_const.add measurable_id)
  have he (p : ℕ × Cn m) : loss (ballLaw m) (u p.1) p.2 M r =
      ∫⁻ x, F p x ∂volume := by
    unfold F
    rw [lintegral_add_left_eq_self]
    unfold G
    rw [lintegral_indicator ballMeas]
    rfl
  simp_rw [he]
  refine le_trans ?_ (lintegral_liminf_le (u := L) hF)
  rw [← lintegral_const]
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (μ := volume) (s := B)) le_rfl)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) ballMeas] with x hx
  have hlen : euclideanLength x ≤ 1 := by
    simpa [euclideanDist] using (show euclideanDist x 0 < 1 from hx).le
  have h1 := eventually_lt_of_limsup_lt ((hp _ (inBallR hlen a ⟨hr.le, le_rfl⟩)).trans_lt
    (EReal.coe_lt_coe_iff.mpr hcd))
  have h2 : Tendsto (fun p : ℕ × Cn m => shift p.2 + x) L (𝓝 x) := by
    have ht : Tendsto Prod.snd L (𝓝 a) := tendsto_snd
    simpa [shift] using (((tendsto_const_nhds (x := a)).sub ht).const_smul r⁻¹).add
      (tendsto_const_nhds (x := x))
  have ho : IsOpen B := isOpen_lt (len_cont.comp (continuous_id.sub continuous_const)) continuous_const
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h2.eventually (ho.eventually_mem hx), tendsto_fst.eventually h1] with p hpx hpj
  unfold F G
  rw [indicator_of_mem hpx, show p.2 + r • (shift p.2 + x) = a + r • x by
    rw [smul_add, show r • shift p.2 = a - p.2 by exact smul_inv_smul₀ hr.ne' _, ← add_assoc, add_sub_cancel]]
  rw [← EReal.real_coe_toENNReal, EReal.coe_sub]
  exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl hpj.le)

private lemma smallBall {a y z : Cn m} {r : ℝ} (hr : 0 < r) (hy : dist y a < r)
    (hz : z ∈ euclideanClosedBall y r) : dist z a < r + r := by
  have hzy : dist z y ≤ r := by
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg hr.le).mpr
    intro i
    exact le_trans (Real.le_sqrt_of_sq_le (Finset.single_le_sum
      (f := fun j => ‖(z-y) j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))) hz
  exact (dist_triangle z y a).trans_lt (add_lt_add_of_le_of_lt hzy hy)

theorem uniformLogGrowth : Specs.uniformLogGrowth := by
  classical
  intro m W b c hw hb hloc hp K hk hkw
  by_contra! bad
  obtain ⟨e, hce, he⟩ := EReal.exists_between_coe_real bad
  obtain ⟨d, hcd, hde⟩ := exists_between (EReal.coe_lt_coe_iff.mp hce)
  let u := fun j => W.piecewise (normalizedLog b j) (fun _ => 0)
  have hu (j) : Measurable (u j) := by
    by_cases hj : j = 0
    · subst j
      have hz : u 0 = fun _ => 0 := by
        funext z
        by_cases h : z ∈ W <;> simp [u, normalizedLog, h]
      rw [hz]
      exact measurable_const
    have hc := ((holomorphicIff hw).mp (hb j (Nat.pos_of_ne_zero hj))).continuousOn
    have hl := ENNReal.continuous_log.comp_continuousOn
      (ENNReal.continuous_ofReal.comp_continuousOn hc.norm)
    have hlog := hl.measurable_piecewise
      (continuousOn_const (c := (0 : EReal))) hw.measurableSet
    have eq : u j = fun z => (↑((j : ℝ)⁻¹) : EReal) *
        W.piecewise (fun x => ENNReal.log (ENNReal.ofReal ‖b j x‖)) (fun _ => 0) z := by
      funext z
      by_cases hz : z ∈ W <;> simp [u, normalizedLog, hz]
    rw [eq]
    exact measurable_const.mul hlog
  have huW (j) (z) (hz : z ∈ W) : u j z = normalizedLog b j z := piecewise_eq_of_mem _ _ _ hz
  have hev : {p : ℕ × Cn m | normalizedLog b p.1 p.2 ≤ e} ∈ (atTop ×ˢ 𝓝ˢ K) := by
    apply hk.mem_prod_nhdsSet_of_forall
    intro a ha
    obtain ⟨N, hn⟩ := hloc a (hkw ha)
    obtain ⟨s, hs, hs'⟩ := Metric.eventually_nhds_iff.mp ((hw.eventually_mem (hkw ha)).and hn)
    let r := s / 2
    have hr : 0 < r := half_pos hs
    let M := max N e
    have hball (y : Cn m) (hy : dist y a < r) (z) (hz : z ∈ euclideanClosedBall y r) :=
      hs' (show dist z a < s by simpa [r] using smallBall hr hy hz)
    have hfat := movingFatou u hu a hr hcd M (by
      intro z hz
      have hzW := (hball a (by simpa using hr) z hz).1
      simp_rw [huW _ z hzW]
      exact hp z hzW)
    have hlt : ENNReal.ofReal (M - e) * ballLaw m univ <
        ENNReal.ofReal (M - d) * ballLaw m univ :=
      ENNReal.mul_lt_mul_left ballMass.ne' (measure_ne_top _ _)
        ((ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr (hde.trans_le (le_max_right N e)))).mpr
          (sub_lt_sub_left hde M))
    change ∀ᶠ p : ℕ × Cn m in atTop ×ˢ 𝓝 a, normalizedLog b p.1 p.2 ≤ e
    filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le hfat),
      tendsto_fst.eventually (eventually_gt_atTop (0 : ℕ)),
      tendsto_snd.eventually (Metric.ball_mem_nhds a hr)] with p hl hj hy
    have hd : euclideanClosedBall p.2 r ⊆ W := fun z hz => (hball _ hy z hz).1
    have hsM := scaledMean hw hj (hb p.1 hj) hr hd
      (M := M) (fun z hz => ((hball _ hy z hz).2 _ hj).trans
        (EReal.coe_le_coe_iff.mpr (le_max_left N e)))
    have eq : loss (ballLaw m) (u p.1) p.2 M r =
        loss (ballLaw m) (normalizedLog b p.1) p.2 M r := by
      apply lintegral_congr_ae
      filter_upwards [ballAE] with x hx
      rw [huW _ _ (hd (inBallR hx p.2 ⟨hr.le, le_rfl⟩))]
    rw [eq] at hl
    by_contra! h
    apply (hl.trans_le hsM).not_ge
    apply mul_le_mul_of_nonneg_right _ bot_le
    rw [← EReal.real_coe_toENNReal, EReal.coe_sub]
    exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl h.le)
  obtain ⟨t, ht, V, hv, htv⟩ := mem_prod_iff.mp hev
  apply he.not_ge
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [ht] with j hj
  exact iSup_le fun z => iSup_le fun hz => htv (a := (j,z)) ⟨hj, subset_of_mem_nhdsSet hv hz⟩

end FourVolumes.AN05
