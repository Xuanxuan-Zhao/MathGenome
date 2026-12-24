import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtDiskCase
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtNoParabolic
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section

open Filter Set Metric Asymptotics
open scoped Topology

namespace YeChenII

open DiskSpec (disk sphereFinite finiteChart)
open LimitSpec (ScaleIsLittleO TendstoLocallyUniformlyOn)
open RatdefsSpec (Rat ratIterate)
open RtRadiusDefSpec (iterateUnivalenceRadius)
open RtShiftSpec
open RtFlowDataSpec (DiskFlowInput FlowMicroscopic FlowDomain flowLift diskFlowSize diskFlowCapMinimum)

open private near_fixed_multiplier from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtNoParabolic

theorem nonlinearReturnExpansion : RtDiskCaseSpec.nonlinearReturnExpansion_type := by
  intro g hg hne
  obtain ⟨⟨hhol, _⟩, hg0, hg'⟩ := hg
  have hz : (0 : ℂ) ∈ DiskSpec.unitDisk := mem_ball_self zero_lt_one
  let p : ℂ → ℂ := fun z => g z - z
  have hp : AnalyticOnNhd ℂ p DiskSpec.unitDisk :=
    ((show DifferentiableOn ℂ g DiskSpec.unitDisk from fun z hz =>
      (hhol.2 z hz).differentiableWithinAt).analyticOnNhd isOpen_ball).sub
        analyticOnNhd_id
  have hpne : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), p z = 0 := by
    intro he
    have heq := hp.eqOn_of_preconnected_of_eventuallyEq
      (g := fun _ => (0 : ℂ)) analyticOnNhd_const
      (convex_ball (0 : ℂ) 1).isPreconnected hz he
    exact hne (fun z hz => sub_eq_zero.mp (heq hz))
  obtain ⟨m, q, hq, hq0, heq⟩ :=
    ((hp 0 hz).exists_eventuallyEq_pow_smul_nonzero_iff).2 hpne
  have he : p =ᶠ[𝓝 (0 : ℂ)] fun z => z ^ m * q z := by
    filter_upwards [heq] with z hz
    simpa [smul_eq_mul] using hz
  have hp0 : p 0 = 0 := by simp [p, hg0]
  have hdg : HasDerivAt g 1 0 := hg' ▸ (hhol.2 0 hz).hasDerivAt
  have hdp : HasDerivAt p 0 0 := by simpa [p, Pi.sub_def, id_def] using hdg.sub (hasDerivAt_id (0 : ℂ))
  have hm : 2 ≤ m := by
    by_contra! hm
    interval_cases m
    · exact hq0 (by simpa using he.eq_of_nhds.symm.trans hp0)
    · have hdq := hq.differentiableAt.hasDerivAt
      have hd : HasDerivAt (fun z : ℂ => z ^ 1 * q z) (q 0) 0 := by
        simpa [Pi.mul_def, id_def] using (hasDerivAt_id (0 : ℂ)).mul hdq
      exact hq0 ((hd.congr_of_eventuallyEq he).unique hdp)
  obtain ⟨K, _, hK⟩ := hq.differentiableAt.hasDerivAt.isBigO_sub.exists_pos
  have hh := hK.bound
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (he.and hh)
  refine ⟨m, q 0, hm, hq0, K, r, hr, fun z hz => ?_⟩
  obtain ⟨he', hh'⟩ := hball z hz
  change ‖p z - q 0 * z ^ m‖ ≤ _
  rw [he', show z ^ m * q z - q 0 * z ^ m = z ^ m * (q z - q 0) by ring,
    norm_mul, norm_pow, pow_succ]
  rw [sub_zero] at hh'
  calc
    ‖z‖ ^ m * ‖q z - q 0‖ ≤ ‖z‖ ^ m * (K * ‖z‖) :=
      mul_le_mul_of_nonneg_left hh' (by positivity)
    _ = _ := by ring

/-- One scale can dominate all three errors to the prescribed powers. -/
private theorem slowScale {l : Filter ℕ} (hl : l ≤ atTop)
    {a b e : ℕ → ℝ} {m : ℕ} (hm : 2 ≤ m)
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0))
    (he : Tendsto e l (𝓝 0)) :
    ∃ α : ℕ → ℝ, (∀ n, 0 < α n) ∧ Tendsto α l (𝓝 0) ∧
      ScaleIsLittleO l a α ∧ ScaleIsLittleO l b (fun n => α n ^ (m - 1)) ∧
      ScaleIsLittleO l e (fun n => α n ^ m) := by
  let δ := fun n => ‖a n‖ + ‖b n‖ + ‖e n‖ + 1 / ((n : ℝ) + 1)
  have hδ : ∀ n, 0 < δ n := fun n => by dsimp [δ]; positivity
  have hδ0 : Tendsto δ l (𝓝 0) := by
    simpa [δ] using ((ha.norm.add hb.norm).add he.norm).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hl)
  let α := fun n => δ n ^ (((m + 1 : ℕ) : ℝ)⁻¹)
  have hα : ∀ n, 0 < α n := fun n => Real.rpow_pos_of_pos (hδ n) _
  have hα0 : Tendsto α l (𝓝 0) := by
    have hp : (0 : ℝ) < (((m + 1 : ℕ) : ℝ)⁻¹) := by positivity
    have ht := hδ0.rpow tendsto_const_nhds (Or.inr hp)
    rw [Real.zero_rpow hp.ne'] at ht
    exact ht
  have hpow n : α n ^ (m + 1) = δ n :=
    Real.rpow_inv_natCast_pow (hδ n).le (by omega)
  have little {u : ℕ → ℝ} {k : ℕ} (hk : k ≤ m) (hu : ∀ n, ‖u n‖ ≤ δ n) :
      ScaleIsLittleO l u (fun n => α n ^ k) := by
    refine ⟨Eventually.of_forall (fun n => pow_pos (hα n) _), IsLittleO.of_bound ?_⟩
    intro ε hε
    filter_upwards [hα0.eventually (eventually_lt_nhds zero_lt_one),
      hα0.eventually (eventually_lt_nhds hε)] with n hn hεn
    rw [Real.norm_of_nonneg (pow_nonneg (hα n).le _)]
    calc
      ‖u n‖ ≤ δ n := hu n
      _ = α n * α n ^ m := by rw [← hpow, pow_succ, mul_comm]
      _ ≤ ε * α n ^ k := mul_le_mul hεn.le
        (pow_le_pow_of_le_one (hα n).le hn.le hk) (by positivity) hε.le
  refine ⟨α, hα, hα0, ?_, little (Nat.sub_le _ _) ?_, little le_rfl ?_⟩
  · simpa only [pow_one] using (little (u := a) (k := 1) (by omega)
        (fun n => by
          change ‖a n‖ ≤ ‖a n‖ + ‖b n‖ + ‖e n‖ + 1 / ((n : ℝ) + 1)
          linarith only [norm_nonneg (b n), norm_nonneg (e n),
            show 0 ≤ 1 / ((n : ℝ) + 1) by positivity]))
  · intro n
    change _ ≤ ‖a n‖ + ‖b n‖ + ‖e n‖ + 1 / ((n : ℝ) + 1)
    linarith only [norm_nonneg (a n), norm_nonneg (e n), show 0 ≤ 1 / ((n : ℝ) + 1) by positivity]
  · intro n
    change _ ≤ ‖a n‖ + ‖b n‖ + ‖e n‖ + 1 / ((n : ℝ) + 1)
    linarith only [norm_nonneg (a n), norm_nonneg (b n), show 0 ≤ 1 / ((n : ℝ) + 1) by positivity]

private def returnError (H : ℕ → ℂ → ℂ) (g : ℂ → ℂ) (n : ℕ) : ℝ :=
  sSup ((fun z => ‖H n z - g z‖) '' closedBall (0 : ℂ) (1 / 2))

private theorem returnError_bound {l : Filter ℕ} {H : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hc : ∀ ε > (0 : ℝ), ∀ᶠ n in l, ∀ z ∈ closedBall (0 : ℂ) (1 / 2),
      ‖H n z - g z‖ < ε) :
    Tendsto (returnError H g) l (𝓝 0) ∧
      ∀ᶠ n in l, ∀ z ∈ closedBall (0 : ℂ) (1 / 2),
        ‖H n z - g z‖ ≤ returnError H g n := by
  have h0 : (0 : ℂ) ∈ closedBall 0 (1 / 2) := mem_closedBall_self (by norm_num)
  have hn n : ((fun z => ‖H n z - g z‖) '' closedBall (0 : ℂ) (1 / 2)).Nonempty :=
    ⟨_, mem_image_of_mem _ h0⟩
  have hb : ∀ᶠ n in l,
      BddAbove ((fun z => ‖H n z - g z‖) '' closedBall (0 : ℂ) (1 / 2)) := by
    filter_upwards [hc 1 zero_lt_one] with n hn
    exact ⟨1, fun _ ⟨z, hz, he⟩ => he ▸ (hn z hz).le⟩
  have hbd : ∀ᶠ n in l, ∀ z ∈ closedBall (0 : ℂ) (1 / 2),
      ‖H n z - g z‖ ≤ returnError H g n :=
    hb.mono fun n h z hz => le_csSup h (mem_image_of_mem _ hz)
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε => ?_, hbd⟩
  filter_upwards [hc (ε / 2) (by positivity), hbd] with n hu hl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((norm_nonneg _).trans (hl 0 h0))]
  refine (csSup_le (hn n) ?_).trans_lt (show ε / 2 < ε by linarith)
  rintro _ ⟨z, hz, rfl⟩
  exact (hu z hz).le

private theorem scaledReturn {d : ℕ} (f : Rat d) (h : ℕ) (x s t z : ℂ) :
    RtShiftSpec.smallReturnAffineConjugate f h x (s * t) z =
      RtShiftSpec.smallReturnAffineConjugate f h x s (t * z) / t := by
  simp only [RtShiftSpec.smallReturnAffineConjugate, RtShiftSpec.smallReturnAffineChart,
    mul_assoc, div_div]

private theorem scaledDeltaEstimate {l : Filter ℕ} {H Δ : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {m : ℕ}
    {c : ℂ} {K r : ℝ} {α : ℕ → ℝ} (hr : 0 < r) (hm : 2 ≤ m)
    (hg : ∀ z ∈ ball (0 : ℂ) r, ‖g z - z - c * z ^ m‖ ≤ K * ‖z‖ ^ (m + 1))
    (hα : ∀ n, 0 < α n) (hα0 : Tendsto α l (𝓝 0))
    (hΔ : ∀ᶠ n in l, ∀ z, Δ n z = H n ((α n : ℂ) * z) / (α n : ℂ) - z)
    (hb : ∀ᶠ n in l, ∀ z ∈ closedBall (0 : ℂ) (1 / 2),
      ‖H n z - g z‖ ≤ returnError H g n)
    (he : ScaleIsLittleO l (returnError H g) (fun n => α n ^ m)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in l, ∀ z ∈ closedBall (0 : ℂ) 2,
      ‖Δ n z / ((α n ^ (m - 1) : ℝ) : ℂ) - c * z ^ m‖ < ε := by
  intro ε hε
  have hrate : Tendsto (fun n => (|K| * (2 : ℝ) ^ (m + 1)) * α n) l (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hα0
  filter_upwards [hΔ, hb, he.2.bound (show 0 < ε / 2 by positivity),
    hα0.eventually (eventually_lt_nhds (show 0 < (1 : ℝ) / 4 by norm_num)),
    hα0.eventually (eventually_lt_nhds (show 0 < r / 2 by positivity)),
    hrate.eventually (eventually_lt_nhds (show 0 < ε / 2 by positivity))]
    with n hd hn hsmall hquarter hnear hrate
  intro z hz
  have hz' : ‖z‖ ≤ 2 := by simpa [mem_closedBall, dist_zero_right] using hz
  let w := (α n : ℂ) * z
  have hw : ‖w‖ = α n * ‖z‖ := by
    simp [w, Complex.norm_real, abs_of_pos (hα n)]
  have hw2 : ‖w‖ ≤ α n * 2 := by
    rw [hw]
    exact mul_le_mul_of_nonneg_left hz' (hα n).le
  have hwa : w ∈ closedBall (0 : ℂ) (1 / 2) := by
    rw [mem_closedBall, dist_zero_right]
    linarith
  have hwr : w ∈ ball (0 : ℂ) r := by
    rw [mem_ball, dist_zero_right]
    linarith
  have hpow : m - 1 + 1 = m := by omega
  have hne : (α n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα n).ne'
  have hrewrite :
      Δ n z / ((α n ^ (m - 1) : ℝ) : ℂ) - c * z ^ m =
        ((H n w - g w) + (g w - w - c * w ^ m)) / ((α n ^ m : ℝ) : ℂ) := by
    rw [hd, Complex.ofReal_pow, Complex.ofReal_pow, ← hpow]
    simp only [w, mul_pow, pow_succ]
    field_simp [hne]
    ring_nf
    rw [show 1 + (m - 1) - 1 = m - 1 by omega]
  rw [hrewrite, norm_div, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (hα n).le _)]
  refine (div_lt_iff₀ (pow_pos (hα n) _)).2 ?_
  have h1 : ‖H n w - g w‖ ≤ (ε / 2) * α n ^ m :=
    (hn w hwa).trans ((le_abs_self _).trans (by
      simpa [Real.norm_eq_abs, abs_of_pos (pow_pos (hα n) m), abs_of_pos (hα n)] using hsmall))
  have h2 : ‖g w - w - c * w ^ m‖ < (ε / 2) * α n ^ m := by
    calc
      _ ≤ |K| * ‖w‖ ^ (m + 1) :=
        (hg w hwr).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      _ ≤ |K| * (α n * 2) ^ (m + 1) := by gcongr
      _ = ((|K| * (2 : ℝ) ^ (m + 1)) * α n) * α n ^ m := by
        rw [mul_pow, pow_succ (α n)]
        ring
      _ < _ := mul_lt_mul_of_pos_right hrate (pow_pos (hα n) m)
  exact (norm_add_le _ _).trans_lt (by linarith)

private theorem diskDisplacementBounds {l : Filter ℕ} {Δ : ℕ → ℂ → ℂ} {c : ℂ} {m : ℕ} {α η : ℕ → ℝ}
    (hc : c ≠ 0) (hm : 2 ≤ m) (hα : ∀ n, 0 < α n) (hα0 : Tendsto α l (𝓝 0))
    (he : ScaleIsLittleO l η (fun n => α n ^ (m - 1)))
    (hΔ : ∀ ε > (0 : ℝ), ∀ᶠ n in l, ∀ z ∈ closedBall (0 : ℂ) 2,
      ‖Δ n z / ((α n ^ (m - 1) : ℝ) : ℂ) - c * z ^ m‖ < ε) :
    (∀ ε > (0 : ℝ), ∀ᶠ n in l, ∀ z ∈ closedBall (0 : ℂ) 2, ‖Δ n z‖ < ε) ∧
      Tendsto (fun n => diskFlowSize (Δ n)) l (𝓝 0) ∧
      ScaleIsLittleO l η (fun n => diskFlowCapMinimum (Δ n)) := by
  have hp : ∀ n, 0 < α n ^ (m - 1) := fun n => pow_pos (hα n) _
  have hp0 : Tendsto (fun n => α n ^ (m - 1)) l (𝓝 0) := by
    simpa [zero_pow (show m - 1 ≠ 0 by omega)] using hα0.pow (m - 1)
  have hnorm n z : ‖Δ n z / ((α n ^ (m - 1) : ℝ) : ℂ)‖ =
      ‖Δ n z‖ / (α n ^ (m - 1)) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hp n).le]
  have hsmall : ∀ ε > (0 : ℝ), ∀ᶠ n in l, ∀ z ∈ closedBall (0 : ℂ) 2, ‖Δ n z‖ < ε := by
    intro ε hε
    let C := 1 + ‖c‖ * (2 : ℝ) ^ m
    have hC : 0 < C := by dsimp [C]; positivity
    have hlim : Tendsto (fun n => C * α n ^ (m - 1)) l (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hp0
    filter_upwards [hΔ 1 zero_lt_one, hlim.eventually (eventually_lt_nhds hε)]
      with n hn hs z hz
    have hz2 : ‖z‖ ≤ 2 := by simpa [mem_closedBall, dist_zero_right] using hz
    have hcz : ‖c * z ^ m‖ ≤ ‖c‖ * (2 : ℝ) ^ m := by
      rw [norm_mul, norm_pow]
      gcongr
    have h := norm_sub_norm_le (Δ n z / ((α n ^ (m - 1) : ℝ) : ℂ)) (c * z ^ m)
    rw [hnorm] at h
    have hh : ‖Δ n z‖ / α n ^ (m - 1) < C := by
      linarith [hn z hz]
    exact ((div_lt_iff₀ (hp n)).mp hh).trans hs
  refine ⟨hsmall, Metric.tendsto_nhds.mpr fun ε hε => ?_, ?_⟩
  · filter_upwards [hsmall (ε / 2) (by positivity)] with n hn
    have hin : disk (0 : ℂ) (3 / 2) ⊆ closedBall 0 2 := by
      intro z hz
      change dist z 0 < 3 / 2 at hz
      rw [mem_closedBall]
      linarith
    let A := (fun z => ‖Δ n z‖) '' disk (0 : ℂ) (3 / 2)
    have hA0 : ‖Δ n 0‖ ∈ A := mem_image_of_mem _ (mem_ball_self (by norm_num))
    have hA : ∀ a ∈ A, a ≤ ε / 2 :=
      fun a ⟨z, hz, he⟩ => he ▸ (hn z (hin hz)).le
    change |sSup A - 0| < ε
    rw [sub_zero, abs_of_nonneg ((norm_nonneg _).trans (le_csSup ⟨_, hA⟩ hA0))]
    exact (csSup_le ⟨_, hA0⟩ hA).trans_lt (by linarith)
  · have hcn : 0 < ‖c‖ / 2 := by
      have := norm_pos_iff.mpr hc
      positivity
    have hcircle : DiskSpec.unitCircle = sphere (0 : ℂ) 1 := frontier_ball _ one_ne_zero
    have hcap : ∀ᶠ n in l, (‖c‖ / 2) * α n ^ (m - 1) ≤ diskFlowCapMinimum (Δ n) := by
      filter_upwards [hΔ (‖c‖ / 2) hcn] with n hn
      apply le_csInf
      · exact ⟨‖Δ n 1‖, mem_image_of_mem _ (by rw [hcircle, mem_sphere, dist_zero_right, norm_one])⟩
      · rintro _ ⟨z, hz, rfl⟩
        have hz1 : ‖z‖ = 1 := by simpa [hcircle, mem_sphere, dist_zero_right] using hz
        have hz2 : z ∈ closedBall (0 : ℂ) 2 := by
          rw [mem_closedBall, dist_zero_right, hz1]
          norm_num
        have hb := norm_sub_norm_le (c * z ^ m) (Δ n z / ((α n ^ (m - 1) : ℝ) : ℂ))
        rw [hnorm, norm_mul, norm_pow, hz1, one_pow, mul_one] at hb
        have hh : ‖c‖ / 2 ≤ ‖Δ n z‖ / α n ^ (m - 1) := by
          linarith [hn z hz2, norm_sub_rev (c * z ^ m) (Δ n z / ((α n ^ (m - 1) : ℝ) : ℂ))]
        exact (le_div_iff₀ (hp n)).1 hh
    have hpos : ∀ᶠ n in l, 0 < diskFlowCapMinimum (Δ n) :=
      hcap.mono fun n h => (mul_pos hcn (hp n)).trans_le h
    refine ⟨hpos, IsLittleO.of_bound fun ε hε => ?_⟩
    filter_upwards [hcap, hpos, he.2.bound (mul_pos hε hcn)] with n hh hpos hη
    rw [Real.norm_of_nonneg hpos.le]
    calc
      ‖η n‖ ≤ (ε * (‖c‖ / 2)) * α n ^ (m - 1) := by
        simpa [Real.norm_of_nonneg (hp n).le] using hη
      _ = ε * ((‖c‖ / 2) * α n ^ (m - 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hε.le

private theorem microscopicDisk {l : Filter ℕ} {d : ℕ} {f : Rat d} {x ℓ : ℕ → ℂ} {h : ℕ → ℕ}
    {η : ℕ → ℝ} {v : ℂ} {s : ℕ → ℂ}
    (hs : ∀ᶠ n in l, s n ≠ 0) (hσ : Tendsto (fun n => ℓ n / s n) l (𝓝 0))
    (hshift : SmallReturnShift l f x ℓ h η v) :
    FlowMicroscopic l (fun n => FlowDomain.disk
      (RtShiftSpec.smallReturnAffineChart (x n) (s n))
      (fun z => RtShiftSpec.smallReturnAffineConjugate f (h n) (x n) (s n) z - z))
      η x ℓ (fun n => ℓ n / s n) v := by
  obtain ⟨_, hℓ, _, _, hη, _, hv, _, hconv⟩ := hshift
  have hℓn n : ℓ n ≠ 0 := norm_pos_iff.mp (hℓ n)
  have hηn n : (η n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hη n).ne'
  have hsmall (K : Set ℂ) (hK : IsCompact K) :
      ∀ᶠ n in l, ∀ u ∈ K, (ℓ n / s n) * u ∈ disk 0 (3 / 2) := by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    have ht : 0 < 1 / (|r| + 1) := by positivity
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp hσ).eventually (eventually_lt_nhds ht)] with n hn u hu
    have hku : ‖u‖ ≤ |r| := (by simpa [mem_closedBall, dist_zero_right] using hr hu :
      ‖u‖ ≤ r).trans (le_abs_self r)
    change dist ((ℓ n / s n) * u) 0 < 3 / 2
    rw [dist_zero_right, norm_mul]
    have hlt := (lt_div_iff₀ (show 0 < |r| + 1 by positivity)).mp hn
    calc
      _ ≤ ‖ℓ n / s n‖ * |r| := mul_le_mul_of_nonneg_left hku (norm_nonneg _)
      _ ≤ ‖ℓ n / s n‖ * (|r| + 1) := by gcongr; linarith
      _ < 1 := hlt
      _ ≤ 3 / 2 := by norm_num
  have hw n (hn : s n ≠ 0) (u : ℂ) :
      RtShiftSpec.smallReturnAffineChart (x n) (s n) ((ℓ n / s n) * u) =
        RtShiftSpec.smallReturnAffineChart (x n) (ℓ n) u := by
    unfold RtShiftSpec.smallReturnAffineChart
    field_simp
  refine ⟨hv, hs.mono (fun n hn => ⟨hℓn n, div_ne_zero (hℓn n) hn⟩), hσ,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro K hK _
    filter_upwards [hsmall K hK] with n hn u hu
    refine ⟨?_, hℓn n⟩
    have hz := hn u hu
    change dist ((ℓ n / s n) * u) 0 < (3 / 2 : ℝ) at hz
    change dist ((ℓ n / s n) * u) 0 < 2
    linarith
  · intro K _ _ ε hε
    filter_upwards [hs] with n hn u _
    change dist ((RtShiftSpec.smallReturnAffineChart (x n) (s n) ((ℓ n / s n) * u) - x n) / ℓ n) u < ε
    rw [hw n hn]
    simpa [RtShiftSpec.smallReturnAffineChart, hℓn n] using hε
  · intro K hK _
    filter_upwards [hsmall K hK, hs] with n hn hs u hu
    exact ⟨hn u hu, div_ne_zero (hℓn n) hs, (hη n).ne'⟩
  · intro K hK _ ε hε
    filter_upwards [hconv K hK (subset_univ _) ε hε, hs] with n hn hs u hu
    have he :
        (RtShiftSpec.smallReturnAffineConjugate f (h n) (x n) (s n) ((ℓ n / s n) * u) -
            (ℓ n / s n) * u) / ((ℓ n / s n) * (η n : ℂ)) =
          (RtShiftSpec.smallReturnAffineConjugate f (h n) (x n) (ℓ n) u - u) / (η n : ℂ) := by
      unfold RtShiftSpec.smallReturnAffineConjugate
      rw [hw n hs u]
      field_simp [hℓn n, hηn n]
    simp only [FlowDomain.Δ, he]
    exact hn u hu

private theorem nonidentityReturnDiskAlong {l : Filter ℕ} (hl : l ≤ atTop) :
    RtDiskCaseSpec.nonidentityReturnDiskProp l := by
  intro d f hd hi μ x ℓ h η v hh hμ hshift hpatch R H g m c hg hconv hm hc hexp
  obtain ⟨K, r, hr, hexp⟩ := hexp
  obtain ⟨hRtop, _, hRH, _, _⟩ := largestDiskScale f hd hi x ℓ h η v l hh hshift
  have hR0 : Tendsto (fun n => ‖ℓ n‖ / R n) l (𝓝 0) := by
    have hh := hRtop.inv_tendsto_atTop
    change Tendsto (fun n => (R n / ‖ℓ n‖)⁻¹) l (𝓝 0) at hh
    simpa only [inv_div] using hh
  have hhalf : closedBall (0 : ℂ) (1 / 2) ⊆ DiskSpec.unitDisk := by
    intro z hz
    rw [mem_closedBall] at hz
    change dist z 0 < 1
    linarith
  obtain ⟨he0, heb⟩ := returnError_bound (H := H) (g := g) fun ε hε =>
    (hconv.2 _ (isCompact_closedBall _ _) hhalf ε hε).mono fun n hn z hz => by
      simpa [dist_eq_norm] using hn z hz
  obtain ⟨α, hα, hα0, hE, hη, he⟩ := slowScale hl hm hR0 hshift.2.2.2.2.2.1 he0
  refine ⟨α, hα, hα0, hE, hη, he, ?_⟩
  let s := fun n => ((α n * R n : ℝ) : ℂ)
  let W := fun n => RtShiftSpec.smallReturnAffineChart (x n) (s n)
  let L := fun n => RtShiftSpec.smallReturnAffineConjugate f (h n) (x n) (s n)
  let Δ := fun n z => L n z - z
  have hsmall : ∀ᶠ n in l, ∀ z ∈ closedBall (0 : ℂ) 2,
      (α n : ℂ) * z ∈ closedBall (0 : ℂ) (1 / 2) := by
    filter_upwards [hα0.eventually (eventually_lt_nhds (show 0 < (1 : ℝ) / 4 by norm_num))]
      with n hn z hz
    rw [mem_closedBall, dist_zero_right] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hα n).le]
    exact (mul_le_mul_of_nonneg_left hz (hα n).le).trans (by linarith)
  have hs : ∀ᶠ n in l, 0 < α n * R n ∧ s n ≠ 0 :=
    hRH.mono fun n hn =>
      ⟨mul_pos (hα n) hn.1, Complex.ofReal_ne_zero.mpr (mul_pos (hα n) hn.1).ne'⟩
  have hsnorm n (hp : 0 < α n * R n) : ‖s n‖ = α n * R n := by
    rw [show s n = ((α n * R n : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg hp.le]
  have hL n z : L n z = H n ((α n : ℂ) * z) / (α n : ℂ) := by
    change RtShiftSpec.smallReturnAffineConjugate f (h n) (x n) (s n) z = _
    rw [show s n = (R n : ℂ) * (α n : ℂ) by simp [s, mul_comm], scaledReturn]
    rfl
  have heΔ := scaledDeltaEstimate hr hm hexp hα hα0
    (Eventually.of_forall fun n z => congrArg (fun q => q - z) (hL n z)) heb he
  obtain ⟨hΔsmall, hsize, hcap⟩ := diskDisplacementBounds hc hm hα hα0 hη heΔ
  refine ⟨heΔ, ?_, ?_⟩
  · refine ⟨⟨Eventually.of_forall hshift.2.2.2.2.1, hshift.2.2.2.2.2.1⟩, ?_, hsize, hcap⟩
    have hmul := nearCenterMultipliersAlong l f hd hi μ x ℓ h η v hh hμ hshift hpatch g hg hconv α hα hα0
    have hfinite := hconv.1 _ (isCompact_closedBall _ _) hhalf
    filter_upwards [hmul, hs, hΔsmall (1 / 2) (by norm_num), hRH, hfinite, hsmall]
      with n hmul hs hΔ hn hfin hsmall
    have hLift : flowLift (Δ n) = L n := by
      funext z
      simp only [flowLift, Δ]
      ring
    have hphys : ∀ z ∈ closedBall (0 : ℂ) 2,
        ratIterate f (h n) (sphereFinite (W n z)) = sphereFinite (W n (L n z)) := by
      intro z hz
      have hf := (hfin (hsmall z hz)).2
      have hchart : RtShiftSpec.smallReturnAffineChart (x n) (R n : ℂ) ((α n : ℂ) * z) = W n z := by
        change x n + (R n : ℂ) * ((α n : ℂ) * z) = x n + s n * z
        push_cast [s]
        ring
      rw [hchart] at hf
      have heq : W n (L n z) = finiteChart (ratIterate f (h n) (sphereFinite (W n z))) := by
        change x n + s n *
          ((finiteChart (ratIterate f (h n) (sphereFinite (W n z))) - x n) / s n) = _
        rw [mul_div_cancel₀ _ hs.2]
        ring
      rw [heq]
      exact (DiskSpec.finiteChart.left_inv hf).symm
    have hcollar : disk (0 : ℂ) (3 / 2) ⊆ closedBall 0 2 := by
      intro z hz
      change dist z 0 < 3 / 2 at hz
      rw [mem_closedBall]
      linarith
    refine ⟨hshift.2.2.2.1 n, ⟨⟨isOpen_ball, ?_⟩, ?_⟩, ⟨isOpen_ball, ?_⟩, ?_, ?_, ?_⟩
    · intro z _
      exact (((hasDerivAt_id z).const_mul (s n)).const_add (x n)).differentiableAt
    · intro z _ w _ heq
      exact mul_left_cancel₀ hs.2 (add_left_cancel heq)
    · intro z hz
      rw [hLift, show L n = (fun z => H n ((α n : ℂ) * z) / (α n : ℂ)) from funext (hL n)]
      exact ((hn.2.1.2 _ (hhalf (hsmall z (hcollar hz)))).comp z
        (((hasDerivAt_id z).const_mul (α n : ℂ)).differentiableAt)).div_const _
    · intro z hz
      refine ⟨?_, ?_⟩
      · have hdz := hΔ z (hcollar hz)
        change dist z 0 < 3 / 2 at hz
        rw [dist_zero_right] at hz
        change dist (flowLift (Δ n) z) 0 < 2
        rw [dist_zero_right]
        exact (norm_add_le _ _).trans_lt (by linarith)
      · rw [hLift]
        exact hphys z (hcollar hz)
    · refine ⟨1 / 2, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact (hΔ z (hcollar hz)).le
    · intro z hz hz0
      have hz1 : ‖z‖ < 1 := by simpa [DiskSpec.unitDisk, DiskSpec.disk] using hz
      have hz2 : z ∈ closedBall (0 : ℂ) 2 := mem_closedBall.mpr (by rw [dist_zero_right]; linarith)
      have hfix : ratIterate f (h n) (sphereFinite (W n z)) = sphereFinite (W n z) := by
        have h := hphys z hz2
        have heq : L n z = z := sub_eq_zero.mp hz0
        rwa [heq] at h
      have hdist : ‖W n z - x n‖ ≤ α n * R n := by
        change ‖x n + s n * z - x n‖ ≤ _
        rw [add_sub_cancel_left, norm_mul, hsnorm n hs.1]
        simpa using mul_le_mul_of_nonneg_left hz1.le hs.1.le
      obtain ⟨hmod, hne⟩ := hmul (W n z) hdist hfix
      have hpoint : (W n z - x n) / s n = z := by
        change (x n + s n * z - x n) / s n = z
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hs.2]
      have hm' := near_fixed_multiplier f (h n) (x n) (W n z) (s n) hs.2 hfix
      rw [hpoint] at hm'
      rw [hLift, show deriv (L n) z = _ from hm']
      exact ⟨hne, hmod⟩
  · apply microscopicDisk (hs.mono fun n hn => hn.2) _ hshift
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine ((isLittleO_iff_tendsto (fun n hn => False.elim ((hα n).ne' hn))).mp hE.2).congr' ?_
    filter_upwards [hs] with n hn
    change ‖ℓ n‖ / R n / α n = ‖ℓ n / s n‖
    rw [norm_div, hsnorm n hn.1, div_div, mul_comm]

theorem nonidentityReturnDisk : RtDiskCaseSpec.nonidentityReturnDisk_type :=
  nonidentityReturnDiskAlong le_rfl

theorem nonidentityReturnDiskUltrafilter :
    RtDiskCaseSpec.nonidentityReturnDiskUltrafilter_type :=
  fun u => nonidentityReturnDiskAlong u.property

end YeChenII
