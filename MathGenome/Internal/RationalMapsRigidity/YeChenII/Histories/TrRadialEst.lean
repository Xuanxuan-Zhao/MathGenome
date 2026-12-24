import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrRadialEst
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRadialMean
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe

noncomputable section

open Filter Set MeasureTheory Metric
open scoped Topology Real

namespace YeChenII

open DiskSpec TrRadialEstSpec
open HiRadialWeightSpec hiding radialPoint

local notation "radialPoint" => HiRadialWeightSpec.radialPoint

private theorem radial_norm (t θ : ℝ) : ‖radialPoint t θ‖ = |t| := by
  simp [HiRadialWeightSpec.radialPoint, Complex.norm_exp]

private theorem radial_sub_norm (s t θ : ℝ) :
    ‖radialPoint s θ - radialPoint t θ‖ = |s - t| := by
  rw [show radialPoint s θ - radialPoint t θ = radialPoint (s - t) θ by
    simp only [HiRadialWeightSpec.radialPoint, Complex.ofReal_sub, sub_mul]]
  exact radial_norm _ _

private theorem radial_mem_unit {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (θ : ℝ) :
    radialPoint t θ ∈ unitDisk := by
  change radialPoint t θ ∈ ball (0 : ℂ) 1
  rwa [mem_ball_zero_iff, radial_norm, abs_of_nonneg ht]

private theorem disk_restriction {g : ℂ → ℂ} (hg : UnivalentOn unitDisk g)
    {a : ℂ} {R : ℝ} (h : R ≤ 1 - ‖a‖) : UnivalentOn (disk a R) g := by
  have hsub : disk a R ⊆ unitDisk := by
    intro z hz
    change z ∈ ball a R at hz
    change z ∈ ball (0 : ℂ) 1
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    have hh := norm_add_le (z - a) a
    rw [sub_add_cancel] at hh
    linarith
  exact ⟨⟨isOpen_ball, fun z hz => hg.1.2 z (hsub hz)⟩, hg.2.mono hsub⟩

private theorem local_radial_distortion {g : ℂ → ℂ} (hg : UnivalentOn unitDisk g)
    {C : ℝ}
    (hC : ∀ (F : ℂ → ℂ) (a : ℂ) (R : ℝ), 0 < R → UnivalentOn (disk a R) F →
      ∀ z ∈ closedBall a ((1 / 2 : ℝ) * R), ∀ w ∈ closedBall a ((1 / 2 : ℝ) * R),
        ‖deriv F w‖ / C ≤ ‖deriv F z‖ ∧
        ‖deriv F z‖ ≤ C * ‖deriv F w‖ ∧
        ‖deriv F w‖ * ‖z - w‖ / C ≤ ‖F z - F w‖ ∧
        ‖F z - F w‖ ≤ C * ‖deriv F w‖ * ‖z - w‖)
    {t s : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hs : t ≤ s) (hs' : s ≤ (1 + t) / 2)
    (θ : ℝ) :
    ‖deriv g (radialPoint t θ)‖ / C ≤ ‖deriv g (radialPoint s θ)‖ ∧
      ‖g (radialPoint s θ) - g (radialPoint t θ)‖ ≤
        C * ‖deriv g (radialPoint t θ)‖ * (s - t) := by
  have hR : 0 < 1 - t := sub_pos.mpr ht'
  have hrestrict : UnivalentOn (disk (radialPoint t θ) (1 - t)) g :=
    disk_restriction hg (by rw [radial_norm, abs_of_nonneg ht])
  have hz : radialPoint s θ ∈ closedBall (radialPoint t θ) ((1 / 2 : ℝ) * (1 - t)) := by
    rw [mem_closedBall, dist_eq_norm, radial_sub_norm, abs_of_nonneg (sub_nonneg.mpr hs)]
    linarith
  have hw : radialPoint t θ ∈ closedBall (radialPoint t θ) ((1 / 2 : ℝ) * (1 - t)) :=
    mem_closedBall_self (by positivity)
  obtain ⟨hlo, _, _, hhi⟩ := hC g _ _ hR hrestrict _ hz _ hw
  rw [radial_sub_norm, abs_of_nonneg (sub_nonneg.mpr hs)] at hhi
  exact ⟨hlo, hhi⟩

private theorem deriv_from_log {g L : ℂ → ℂ} {y : ℂ}
    (hL : HolomorphicOn unitDisk L) (hexp : ∀ z ∈ unitDisk, Complex.exp (L z) = g z - y)
    {z : ℂ} (hz : z ∈ unitDisk) :
    ‖deriv g z‖ = ‖g z - y‖ * ‖deriv L z‖ := by
  have he : (fun w => Complex.exp (L w) + y) =ᶠ[𝓝 z] g := by
    filter_upwards [hL.1.mem_nhds hz] with w hw
    rw [hexp w hw, sub_add_cancel]
  have hd := ((Complex.hasDerivAt_exp (L z)).comp z (hL.2 z hz).hasDerivAt).add_const y
  rw [(hd.congr_of_eventuallyEq he.symm).deriv, hexp z hz, norm_mul]

private theorem eventual_derivative_bound {g : ℂ → ℂ} (hg : UnivalentOn unitDisk g)
    {gstar : ℝ → ℂ}
    (hlim : ∀ᵐ θ : ℝ ∂volume,
      Tendsto (fun t => g (radialPoint t θ)) (𝓝[<] 1) (𝓝 (gstar θ))) :
    ∀ᵐ θ : ℝ ∂volume, ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℝ in 𝓝[<] 1,
      (1 - t) * ‖deriv g (radialPoint t θ)‖ ≤ B * (1 - t) ^ (1 / 4 : ℝ) := by
  classical
  obtain ⟨C, hC, hdist⟩ := koebeTwoPoint (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨y, hy⟩ := univalentDisk_omits_point g hg
  obtain ⟨L, hL, hexp⟩ := existsLogBranch g y hg hy
  let H : ℂ → ℝ := fun z => ‖deriv L z‖
  have hd : DifferentiableOn ℂ L unitDisk :=
    fun z hz => (hL.1.2 z hz).differentiableWithinAt
  have hm : Measurable (unitDisk.indicator H) :=
    (hd.deriv hL.1.1).continuousOn.norm.measurable_piecewise continuousOn_const hL.1.1.measurableSet
  have he : weightedDiskEnergy H < ⊤ := (logBranchEnergy g L y hg hy hL.1 hexp).2
  obtain ⟨_, htail⟩ := radialWeightBound H hm (fun _ _ => norm_nonneg _) he
  filter_upwards [hlim, htail] with θ hθ htailθ
  let M : ℝ := ‖gstar θ - y‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hnear : ∀ᶠ r : ℝ in 𝓝[<] 1, ‖g (radialPoint r θ) - y‖ ≤ M := by
    filter_upwards [hθ (ball_mem_nhds (gstar θ) zero_lt_one)] with r hr
    change g (radialPoint r θ) ∈ ball (gstar θ) 1 at hr
    rw [mem_ball, dist_eq_norm] at hr
    have hh := norm_add_le (g (radialPoint r θ) - gstar θ) (gstar θ - y)
    rw [sub_add_sub_cancel] at hh
    dsimp [M]
    linarith
  obtain ⟨s₀, hs₀, hnear'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hnear
  have hs : max s₀ (1 / 2) < 1 := max_lt hs₀ (by norm_num)
  let P := radialWeightProfile H θ
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  refine ⟨2 * (C * M) * (√(2 : ℝ) * P) + 1, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hs] with t ht
  have ht₀ : t ∈ Ico (1 / 2 : ℝ) 1 := ⟨(le_max_right s₀ (1 / 2)).trans ht.1.le, ht.2⟩
  let u := (1 + t) / 2
  have htu : t < u := by dsimp [u]; linarith [ht.2]
  have hu : u < 1 := by dsimp [u]; linarith [ht.2]
  obtain ⟨hi, hb⟩ := htailθ t ht₀
  have hsub : Ioo t u ⊆ Ioo t 1 := Ioo_subset_Ioo_right hu.le
  -- Lower distortion on this half-radius interval turns the integral bound
  -- for the logarithmic derivative into a pointwise bound for the derivative of g.
  have hmono : ∀ r ∈ Ioo t u,
      ‖deriv g (radialPoint t θ)‖ / (C * M) ≤ H (radialPoint r θ) := by
    intro r hr
    have hr' : r < 1 := hr.2.trans hu
    have hr₀ : 0 ≤ r := by linarith [ht₀.1, hr.1]
    have hlow := (local_radial_distortion hg hdist (by linarith [ht₀.1]) ht.2
      hr.1.le hr.2.le θ).1
    rw [deriv_from_log hL.1 hexp (radial_mem_unit hr₀ hr' θ)] at hlow
    have hnorm := hnear' (show r ∈ Ioo s₀ 1 from
      ⟨(le_max_left s₀ (1 / 2)).trans_lt (ht.1.trans hr.1), hr'⟩)
    rw [div_mul_eq_div_div, div_le_iff₀ hM]
    calc
      _ ≤ ‖g (radialPoint r θ) - y‖ * H (radialPoint r θ) := hlow
      _ ≤ M * H (radialPoint r θ) :=
        mul_le_mul_of_nonneg_right hnorm (norm_nonneg (deriv L (radialPoint r θ)))
      _ = _ := mul_comm _ _
  have hle : (u - t) * (‖deriv g (radialPoint t θ)‖ / (C * M)) ≤
      ∫ r in Ioo t u, H (radialPoint r θ) := by
    simpa [Real.volume_Ioo, max_eq_left (sub_nonneg.mpr htu.le), mul_comm] using
      (setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioo])) (hi.mono_set hsub)
        measurableSet_Ioo hmono)
  have hh : (1 - t) * ‖deriv g (radialPoint t θ)‖ ≤
      (2 * (C * M)) * (√(2 : ℝ) * (1 - t) ^ (1 / 4 : ℝ) * P) := by
    have ht' := hle.trans ((setIntegral_mono_set hi
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hsub)).trans hb)
    have hCM : 0 < C * M := mul_pos (by linarith) hM
    have hb' : ((1 - t) * ‖deriv g (radialPoint t θ)‖) / (C * M) ≤
        2 * (√(2 : ℝ) * (1 - t) ^ (1 / 4 : ℝ) * P) := by
      rw [mul_div_assoc]
      calc
        _ = 2 * ((u - t) * (‖deriv g (radialPoint t θ)‖ / (C * M))) := by dsimp [u]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ht' (by norm_num)
    convert (div_le_iff₀ hCM).mp hb' using 1
    ring
  exact hh.trans (by
    have hp : 0 ≤ (1 - t) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _
    nlinarith only [hp])

-- Recenter each point in a Stolz region on a radial disk. The point stays
-- in a fixed inner subdisk, with the fraction depending only on the aperture.
private theorem cone_disk_geometry {z u : ℂ} {K : ℝ} (hu : ‖u‖ = 1)
    (hz : ‖z‖ < 1) (hK : 0 ≤ K) (hcone : ‖z - u‖ ≤ K * (1 - ‖z‖)) :
    let S := 2 * (K ^ 2 + 1)
    let t := 1 - S * (1 - ‖z‖)
    let ρ := √(1 - 1 / (2 * S))
    0 ≤ t → ‖z - t • u‖ ≤ ρ * (1 - t) := by
  dsimp only
  let S := 2 * (K ^ 2 + 1)
  let δ := 1 - ‖z‖
  let t := 1 - S * δ
  let ρ := √(1 - 1 / (2 * S))
  change 0 ≤ t → ‖z - t • u‖ ≤ ρ * (1 - t)
  intro ht
  have hS : 1 ≤ S := by dsimp [S]; nlinarith [sq_nonneg K]
  have hδ : 0 < δ := sub_pos.mpr hz
  have hδ' : δ ≤ 1 := by dsimp [δ]; linarith [norm_nonneg z]
  have ht' : t ≤ 1 := by dsimp [t]; nlinarith [mul_nonneg (show 0 ≤ S by linarith) hδ.le]
  have hR : 1 - t = S * δ := by dsimp [t]; ring
  have hρ : ρ ^ 2 = 1 - 1 / (2 * S) := Real.sq_sqrt (by
    have hp : 0 < 2 * S := by linarith
    have hle : 1 / (2 * S) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
    linarith)
  have hid : ‖z - t • u‖ ^ 2 = t * ‖z - u‖ ^ 2 + (1 - t) * (‖z‖ ^ 2 - t) := by
    rw [norm_sub_sq_real, norm_sub_sq_real z u, inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht, hu]
    simp only [mul_one, one_pow]
    ring
  have h₁ : t * ‖z - u‖ ^ 2 ≤ (K * δ) ^ 2 :=
    (mul_le_of_le_one_left (sq_nonneg _) ht').trans
      ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK hδ.le)).mpr hcone)
  have h₂ : ‖z‖ ^ 2 - t ≤ (S - 1) * δ := by
    have he : ‖z‖ = 1 - δ := by dsimp [δ]; ring
    have hh : δ ^ 2 ≤ δ := by nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hδ')]
    rw [he]
    dsimp only [t]
    nlinarith only [hh]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr ht'))).mp
  calc
    _ ≤ (K * δ) ^ 2 + (1 - t) * ((S - 1) * δ) := by
      rw [hid]
      exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ht'))
    _ ≤ (S ^ 2 - S / 2) * δ ^ 2 := by
      rw [hR]
      have hh : S / 2 - K ^ 2 = 1 := by dsimp [S]; ring
      nlinarith only [congrArg (fun x : ℝ => x * δ ^ 2) hh, sq_nonneg δ]
    _ = ρ ^ 2 * (1 - t) ^ 2 := by
      rw [hρ, hR]
      have hn : S ≠ 0 := by linarith
      field_simp
    _ = (ρ * (1 - t)) ^ 2 := (mul_pow _ _ _).symm

private theorem nontangential_of_derivative {g : ℂ → ℂ} (hg : UnivalentOn unitDisk g)
    {θ : ℝ} {v : ℂ}
    (hlim : Tendsto (fun t => g (radialPoint t θ)) (𝓝[<] 1) (𝓝 v))
    {B : ℝ}
    (hder : ∀ᶠ t : ℝ in 𝓝[<] 1,
      (1 - t) * ‖deriv g (radialPoint t θ)‖ ≤ B * (1 - t) ^ (1 / 4 : ℝ))
    (K : ℝ) (hK : 1 < K) :
    Tendsto g (𝓝[approachRegion θ K] (radialPoint 1 θ)) (𝓝 v) := by
  let u := radialPoint 1 θ
  let S := 2 * (K ^ 2 + 1)
  let ρ := √(1 - 1 / (2 * S))
  let t : ℂ → ℝ := fun z => 1 - S * (1 - ‖z‖)
  let l := 𝓝[approachRegion θ K] u
  have hu : ‖u‖ = 1 := by simp [u, radial_norm]
  have hS : 0 < S := by dsimp [S]; positivity
  have hρ : ρ < 1 := by
    dsimp [ρ]
    apply (Real.sqrt_lt' zero_lt_one).mpr
    have hp : 0 < 1 / (2 * S) := one_div_pos.mpr (mul_pos (by norm_num) hS)
    nlinarith only [hp]
  obtain ⟨D, hD, hd⟩ := koebeTwoPoint ρ (Real.sqrt_nonneg _) hρ
  have htcont : Continuous t := by dsimp [t]; fun_prop
  have ht₁ : t u = 1 := by simp [t, hu]
  have htn : Tendsto t l (𝓝 1) := by
    rw [← ht₁]
    exact (htcont.tendsto u).mono_left nhdsWithin_le_nhds
  have hregion : ∀ᶠ z in l, z ∈ approachRegion θ K := self_mem_nhdsWithin
  have htl : Tendsto t l (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨htn, ?_⟩
    filter_upwards [hregion] with z hz
    have hn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
    exact sub_lt_self _ (mul_pos hS (sub_pos.mpr hn))
  have hsmall : ∀ᶠ z in l, ‖g z - g (radialPoint (t z) θ)‖ ≤
      D * B * (1 - t z) ^ (1 / 4 : ℝ) := by
    filter_upwards [hregion, htl.eventually (Ioo_mem_nhdsLT zero_lt_one), htl.eventually hder]
      with z hz htz hzder
    let a := radialPoint (t z) θ
    have hR : 0 < 1 - t z := sub_pos.mpr htz.2
    have hrestrict : UnivalentOn (disk a (1 - t z)) g :=
      disk_restriction hg (by rw [radial_norm, abs_of_nonneg htz.1.le])
    have hr : ‖z - a‖ ≤ ρ * (1 - t z) := by
      have ha : a = t z • u := by simp [a, u, HiRadialWeightSpec.radialPoint, Complex.real_smul]
      rw [ha]
      exact cone_disk_geometry hu (mem_ball_zero_iff.mp hz.1) (by linarith) hz.2 htz.1.le
    have hzball := mem_closedBall.mpr (by rwa [dist_eq_norm] : dist z a ≤ ρ * (1 - t z))
    have haball : a ∈ closedBall a (ρ * (1 - t z)) := mem_closedBall_self (by positivity)
    have hsec := (hd g a _ hR hrestrict z hzball a haball).2.2.2
    have hdist : ‖z - a‖ ≤ 1 - t z :=
      hr.trans (mul_le_of_le_one_left hR.le hρ.le)
    calc
      _ ≤ D * ‖deriv g a‖ * ‖z - a‖ := hsec
      _ ≤ D * ((1 - t z) * ‖deriv g a‖) := by
        rw [mul_comm (1 - t z) ‖deriv g a‖, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hdist (mul_nonneg (by linarith) (norm_nonneg _))
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hzder (by linarith)
  have hmajor : Tendsto (fun z => D * B * (1 - t z) ^ (1 / 4 : ℝ)) l (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => D * B * (1 - r) ^ (1 / 4 : ℝ)) :=
      continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
        (fun _ => Or.inr (by norm_num)))
    simpa [Function.comp_def] using (hc.tendsto 1).comp htn
  have herr : Tendsto (fun z => g z - g (radialPoint (t z) θ)) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hsmall hmajor)
  simpa using herr.add (hlim.comp htl)

private theorem dyadic_gap (m : ℕ) : 1 - dyadicRadius m = (1 / 2 : ℝ) ^ m := by
  simp [dyadicRadius, inv_pow]

private theorem dyadic_nonneg (m : ℕ) : 0 ≤ dyadicRadius m := by
  have h := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (n := m)
  linarith [dyadic_gap m]

private theorem dyadic_lt_one (m : ℕ) : dyadicRadius m < 1 := by
  linarith [dyadic_gap m, pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m]

private theorem dyadic_succ (m : ℕ) : dyadicRadius (m + 1) = (1 + dyadicRadius m) / 2 := by
  have h := dyadic_gap (m + 1)
  rw [pow_succ] at h
  linarith [dyadic_gap m]

private theorem dyadic_tendsto : Tendsto dyadicRadius atTop (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall dyadic_lt_one⟩
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have he (m : ℕ) : dyadicRadius m = 1 - (1 / 2 : ℝ) ^ m := by linarith [dyadic_gap m]
  rw [show dyadicRadius = fun m => 1 - (1 / 2 : ℝ) ^ m from funext he]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

private theorem dyadic_bound {g : ℂ → ℂ} {θ B : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝[<] 1,
      (1 - t) * ‖deriv g (radialPoint t θ)‖ ≤ B * (1 - t) ^ (1 / 4 : ℝ)) :
    ∀ᶠ m : ℕ in atTop, dyadicDerivative g m θ ≤ B * (1 / 2 : ℝ) ^ ((m : ℝ) / 4) := by
  filter_upwards [dyadic_tendsto.eventually h] with m hm
  have he : dyadicDerivative g m θ = (1 - dyadicRadius m) * ‖deriv g (dyadicPoint m θ)‖ := by
    simp [dyadicDerivative, dyadicRadius]
  rw [he, show (m : ℝ) / 4 = (m : ℝ) * (1 / 4) by ring,
    Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), ← dyadic_gap]
  exact hm

private theorem exists_tail_max {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (h : Tendsto a atTop (𝓝 0)) (N : ℕ) :
    ∃ m ≥ N, ∀ k ≥ m, a k ≤ a m := by
  by_cases hp : ∃ j ≥ N, 0 < a j
  · obtain ⟨j, hj, hj'⟩ := hp
    obtain ⟨L, hL⟩ := eventually_atTop.mp (h.eventually (Iio_mem_nhds hj'))
    let F := Finset.Icc N (max j L)
    have hjF : j ∈ F := Finset.mem_Icc.mpr ⟨hj, le_max_left ..⟩
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image F a ⟨j, hjF⟩
    refine ⟨m, (Finset.mem_Icc.mp hm).1, fun k hk => ?_⟩
    by_cases hk' : k ≤ max j L
    · exact hmax k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1.trans hk, hk'⟩)
    · exact (hL k ((le_max_right j L).trans (le_of_not_ge hk'))).le.trans (hmax j hjF)
  · refine ⟨N, le_rfl, fun k hk => ?_⟩
    exact (le_of_not_gt fun hpos => hp ⟨k, hk, hpos⟩).trans (ha N)

-- Maximize the rescaled sequence on a tail to control all later dyadic steps.
private theorem geometrically_controlled_tail {d : ℕ → ℝ}
    (hd : ∀ k, 0 ≤ d k) {q B : ℝ} (hq : 0 < q) (hq' : q < 1)
    (he : ∀ᶠ k : ℕ in atTop, d k ≤ B * (q ^ 2) ^ k) (N : ℕ) :
    ∃ m ≥ N, ∀ n : ℕ, d (m + n) ≤ q ^ n * d m := by
  let a : ℕ → ℝ := fun k => d k / q ^ k
  have ha : ∀ k, 0 ≤ a k := fun k => div_nonneg (hd k) (pow_nonneg hq.le k)
  have halim : Tendsto a atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun k : ℕ => B * q ^ k) (Eventually.of_forall ha) ?_ ?_
    · filter_upwards [he] with k hk
      apply (div_le_iff₀ (pow_pos hq k)).mpr
      simpa only [pow_two, mul_pow, mul_assoc] using hk
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul B
  obtain ⟨m, hm, hmax⟩ := exists_tail_max ha halim N
  refine ⟨m, hm, fun n => ?_⟩
  have hx : d (m + n) ≤ (d m / q ^ m) * q ^ (m + n) :=
    (div_le_iff₀ (pow_pos hq (m + n))).mp (hmax (m + n) (Nat.le_add_right m n))
  rw [pow_add, ← mul_assoc, div_mul_cancel₀ _ (pow_pos hq m).ne', mul_comm] at hx
  exact hx

private theorem radial_tail_from_geometric {f : ℝ → ℂ} {d : ℕ → ℝ} {D q : ℝ}
    (hD : 0 ≤ D) (hq : 0 ≤ q) (hq' : q < 1) (hd : ∀ k, 0 ≤ d k)
    (hstep : ∀ k t, t ∈ Icc (dyadicRadius k) (dyadicRadius (k + 1)) →
      ‖f t - f (dyadicRadius k)‖ ≤ D * d k)
    {m : ℕ} (hm : ∀ n : ℕ, d (m + n) ≤ q ^ n * d m) :
    ∀ t ∈ Ico (dyadicRadius m) 1, ‖f t - f (dyadicRadius m)‖ ≤ (D / (1 - q)) * d m := by
  let A := (D / (1 - q)) * d m
  have hA : 0 ≤ A := mul_nonneg (div_nonneg hD (sub_nonneg.mpr hq'.le)) (hd m)
  have hgeom : A * (1 - q) = D * d m := by
    dsimp [A]
    have hn : 1 - q ≠ 0 := sub_ne_zero.mpr hq'.ne'
    field_simp
  have hrad : Monotone dyadicRadius := monotone_nat_of_le_succ fun n => by
    rw [dyadic_succ]
    linarith [dyadic_lt_one n]
  have hpartial : ∀ n t, t ∈ Icc (dyadicRadius m) (dyadicRadius (m + n)) →
      ‖f t - f (dyadicRadius m)‖ ≤ A * (1 - q ^ n) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have he : t = dyadicRadius m := le_antisymm ht.2 ht.1
      simp [he]
    | succ n ih =>
      intro t ht
      have hqpow := pow_nonneg hq n
      have hpow : q ^ (n + 1) ≤ q ^ n := by
        rw [pow_succ]
        exact mul_le_of_le_one_right hqpow hq'.le
      have hn := hrad (Nat.le_add_right m n)
      by_cases htn : t ≤ dyadicRadius (m + n)
      · exact (ih t ⟨ht.1, htn⟩).trans
          (mul_le_mul_of_nonneg_left (sub_le_sub_left hpow 1) hA)
      · have hfirst := hstep (m + n) t ⟨le_of_not_ge htn, by simpa [Nat.add_assoc] using ht.2⟩
        have hsecond := ih (dyadicRadius (m + n)) ⟨hn, le_rfl⟩
        have hs := norm_add_le (f t - f (dyadicRadius (m + n)))
          (f (dyadicRadius (m + n)) - f (dyadicRadius m))
        rw [sub_add_sub_cancel] at hs
        calc
          _ ≤ D * d (m + n) + A * (1 - q ^ n) := hs.trans (add_le_add hfirst hsecond)
          _ ≤ D * (q ^ n * d m) + A * (1 - q ^ n) :=
            add_le_add (mul_le_mul_of_nonneg_left (hm n) hD) le_rfl
          _ = _ := by
            rw [pow_succ, mul_left_comm D, ← hgeom]
            ring
  intro t ht
  have hl := (tendsto_nhds_of_tendsto_nhdsWithin dyadic_tendsto).eventually (Ioi_mem_nhds ht.2)
  obtain ⟨L, hL⟩ := eventually_atTop.mp hl
  have hp := hpartial L t ⟨ht.1, (hL (m + L) (Nat.le_add_left L m)).le⟩
  exact hp.trans (by
    change _ ≤ A
    exact mul_le_of_le_one_right hA (by linarith [pow_nonneg hq L]))

theorem radialEstimates : TrRadialEstSpec.radialEstimates_type := by
  obtain ⟨D, hD, hdist⟩ := koebeTwoPoint (1 / 2) (by norm_num) (by norm_num)
  let q : ℝ := (1 / 2 : ℝ) ^ (1 / 8 : ℝ)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq' : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  refine ⟨D / (1 - q), 1 / 16, div_pos (by linarith) (sub_pos.mpr hq'), by norm_num, ?_⟩
  intro g hg
  obtain ⟨gstar, hlim, hmean⟩ := univalentRadialMean g hg
  have hder := eventual_derivative_bound hg (hlim.mono fun _ h => h.2)
  refine ⟨gstar, ?_, hmean, ?_⟩
  · filter_upwards [hlim, hder] with θ hθ hderθ
    obtain ⟨B, _, hbound⟩ := hderθ
    exact ⟨hθ.1, nontangential_of_derivative hg hθ.2 hbound⟩
  · filter_upwards [hder] with θ hderθ
    obtain ⟨B, hB, hbound⟩ := hderθ
    have hb := dyadic_bound hbound
    refine ⟨⟨B, hB, hb⟩, fun N => ?_⟩
    let d := fun m => dyadicDerivative g m θ
    have hd (m : ℕ) : 0 ≤ d m := by dsimp [d, dyadicDerivative]; positivity
    have hqpow (k : ℕ) : (1 / 2 : ℝ) ^ ((k : ℝ) / 4) = (q ^ 2) ^ k := by
      rw [show (k : ℝ) / 4 = (1 / 8 : ℝ) * ((2 * k : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_mul_natCast (by norm_num), pow_mul]
    have hdecay : ∀ᶠ k : ℕ in atTop, d k ≤ B * (q ^ 2) ^ k := by
      filter_upwards [hb] with k hk
      rwa [← hqpow]
    obtain ⟨m, hm, hgm⟩ := geometrically_controlled_tail hd hq hq' hdecay N
    refine ⟨m, hm, ?_, ?_⟩
    · apply radial_tail_from_geometric (f := fun t => g (radialPoint t θ))
        (by linarith : 0 ≤ D) hq.le hq' hd _ hgm
      intro k t ht
      have ht' : t ≤ (1 + dyadicRadius k) / 2 := dyadic_succ k ▸ ht.2
      have hsec := (local_radial_distortion hg hdist (dyadic_nonneg k) (dyadic_lt_one k)
        ht.1 ht' θ).2
      refine hsec.trans ?_
      have hgap : t - dyadicRadius k ≤ ((2 : ℝ) ^ k)⁻¹ := by
        have hgap' : 1 - dyadicRadius k = ((2 : ℝ) ^ k)⁻¹ := by simp [dyadicRadius]
        linarith [dyadic_lt_one k]
      dsimp [d, dyadicDerivative, dyadicPoint]
      rw [mul_comm (((2 : ℝ) ^ k)⁻¹), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hgap
        (mul_nonneg (by linarith) (norm_nonneg _))
    · let R := ((2 : ℝ) ^ m)⁻¹ / 4
      have hR : 0 < R := by dsimp [R]; positivity
      have hrestrict : UnivalentOn (disk (dyadicPoint m θ) R) g :=
        disk_restriction hg (by
          rw [dyadicPoint, radial_norm, abs_of_nonneg (dyadic_nonneg m)]
          dsimp [R, dyadicRadius]
          linarith [inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m)])
      have hradius : (1 / 16 : ℝ) * dyadicDerivative g m θ =
          R * ‖deriv g (dyadicPoint m θ)‖ / 4 := by
        dsimp [R, dyadicDerivative]
        ring
      rw [hradius]
      exact quarter g (dyadicPoint m θ) R hR hrestrict

end YeChenII
