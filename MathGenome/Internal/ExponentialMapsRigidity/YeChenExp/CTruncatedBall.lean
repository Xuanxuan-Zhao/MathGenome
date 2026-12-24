import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CTruncatedBall
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CTruncDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section

open Set Metric MeasureTheory D12Complex
open scoped ENNReal

namespace YeChenExp

open private pair_comp pair_symm pair_deriv_mul from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open private plane_cover_of_pair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws
open private distance_lt_top_mem_component disk_distance_zero_value from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic

private theorem norm_lt_one_of_mem {z : ℂ} (hz : z ∈ unitDisk) : ‖z‖ < 1 :=
  mem_ball_zero_iff.mp hz

private theorem zero_in_disk : (0 : ℂ) ∈ unitDisk :=
  mem_ball_self zero_lt_one

private theorem disk_ball_norm_bounds {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    (w ∈ hyperbolicBall unitDisk 0 (ENNReal.ofReal ρ) → w ∈ unitDisk ∧ ‖w‖ < ρ) ∧
    (‖w‖ < ρ / 4 → w ∈ hyperbolicBall unitDisk 0 (ENNReal.ofReal ρ)) := by
  have compare (hw : w ∈ unitDisk) :
      w ∈ hyperbolicBall unitDisk 0 (ENNReal.ofReal ρ) ↔ 2 * Real.artanh ‖w‖ < ρ := by
    change hyperbolicDistance unitDisk 0 w < _ ↔ _
    rw [disk_distance_zero_value hw, ENNReal.ofReal_lt_ofReal_iff hρ]
  have art (hw : w ∈ unitDisk) :
      2 * Real.artanh ‖w‖ = Real.log ((1 + ‖w‖) / (1 - ‖w‖)) := by
    rw [Real.artanh_eq_half_log ⟨by linarith [norm_nonneg w], (norm_lt_one_of_mem hw).le⟩]
    ring
  constructor
  · intro hw
    have hw' : w ∈ unitDisk := connectedComponentIn_subset _ _
      (distance_lt_top_mem_component (show hyperbolicDistance unitDisk 0 w < ⊤ from
        lt_trans hw ENNReal.ofReal_lt_top))
    have h := (compare hw').mp hw
    rw [art hw'] at h
    have hl := Real.log_le_sub_one_of_pos
      (show 0 < (1 - ‖w‖) / (1 + ‖w‖) from div_pos (by linarith [norm_lt_one_of_mem hw']) (by positivity))
    rw [← inv_div, Real.log_inv, inv_div] at hl
    have hh : ‖w‖ ≤ 1 - (1 - ‖w‖) / (1 + ‖w‖) := by
      rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg w, norm_lt_one_of_mem hw']
    exact ⟨hw', by linarith⟩
  · intro hw
    have hw' : w ∈ unitDisk := mem_ball_zero_iff.mpr (by linarith)
    apply (compare hw').mpr
    rw [art hw']
    have hv : 0 < 1 - ‖w‖ := by linarith
    apply (Real.log_le_sub_one_of_pos (div_pos (by positivity) hv)).trans_lt
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith : 0 < 1 - ‖w‖)]
    nlinarith [mul_nonneg (show 0 ≤ 1 - ρ by linarith) (norm_nonneg w)]

private theorem koebe_pair_growth {V : Set ℂ} {f g : ℂ → ℂ}
    (hp : BiholomorphicPair unitDisk V f g) {w : ℂ} (hw : w ∈ unitDisk) :
    ‖deriv f 0‖ * (‖w‖ / (1 + ‖w‖) ^ 2) ≤ ‖f w - f 0‖ ∧
      ‖f w - f 0‖ ≤ ‖deriv f 0‖ * (‖w‖ / (1 - ‖w‖) ^ 2) := by
  let a := deriv f 0
  have ha : a ≠ 0 := by
    intro h
    have hprod := pair_deriv_mul hp zero_in_disk
    change deriv g (f 0) * a = 1 at hprod
    simp [h] at hprod
  let F := fun v => (f v - f 0) / a
  have hF : UnivalentOn unitDisk F := by
    refine ⟨⟨hp.1.1, fun v hv => ?_⟩, ?_⟩
    · exact (((hp.1.2 v hv).hasDerivAt.sub_const _).div_const a).differentiableAt
    · intro v hv u hu he
      apply hp.2.2.2.2.1.injOn hv hu
      change (f v - f 0) / a = (f u - f 0) / a at he
      exact sub_left_inj.mp ((div_left_inj' ha).mp he)
  have hd : HasDerivAt F 1 0 := by
    simpa [F, a, ha] using (((hp.1.2 0 zero_in_disk).hasDerivAt.sub_const (f 0)).div_const a)
  have h := koebe_growth F hF (by simp [F]) hd.deriv w hw
  change _ ≤ ‖(f w - f 0) / a‖ ∧ ‖(f w - f 0) / a‖ ≤ _ at h
  simp only [norm_div] at h
  rw [le_div_iff₀ (norm_pos_iff.mpr ha)] at h
  rw [div_le_iff₀ (norm_pos_iff.mpr ha)] at h
  simpa [mul_comm, a] using h

private theorem chain_chart_data {U : ℝ → Set ℂ} {K : ℝ} {x : ℂ}
    (hU : IsChainDomain (U K)) (hx : x ∈ U K) (hx₀ : x ≠ 0) :
    BiholomorphicPair unitDisk (U K) (chainInverseChart U K) (chainChart U K) ∧
      chainInverseChart U K 0 = 0 ∧
      0 < ‖chainChart U K x‖ ∧
      centeredGreen (U K) x = ENNReal.ofReal (-Real.log ‖chainChart U K x‖) := by
  have hC := isRiemannComponent_of_domain hU.1 hU.2.1 hU.2.2.1 hU.2.2.2
  have hcomp := hU.2.1.isPathConnected.isConnected.isPreconnected.connectedComponentIn hU.2.2.2
  obtain ⟨_, hp, h0, _⟩ := normalized_riemann_pair hC
  rw [hcomp] at hp
  change BiholomorphicPair unitDisk (U K) (chainInverseChart U K) (chainChart U K) at hp
  change chainInverseChart U K 0 = 0 at h0
  refine ⟨hp, h0, norm_pos_iff.mpr (fun he => hx₀ ?_), ?_⟩
  · have hinv := hp.2.2.2.2.2 hx
    rw [he, h0] at hinv
    exact hinv.symm
  · change Specs.YeChenExp.Geometry.green (U K) 0 x = _
    rw [Specs.YeChenExp.Geometry.green, ite_eq_right (not_not_intro hU.2.2.2), ite_eq_right hx₀,
      ite_eq_left ⟨hC, hcomp.symm ▸ hx⟩]
    rfl

private theorem height_bounds {M s : ℝ} (hM : 0 < M) (hs : 0 < s) (hs₁ : s < 1)
    (hg : ENNReal.ofReal (-Real.log s) ≤ ENNReal.ofReal M) :
    Real.exp (-M) ≤ s ∧ Real.exp (-M) * (-Real.log s) ≤ 1 - s ^ 2 := by
  have hgn := neg_nonneg.mpr (Real.log_nonpos hs.le hs₁.le)
  have hlog := (ENNReal.ofReal_le_ofReal_iff hM.le).mp hg
  have ha : Real.exp (-M) ≤ s := by
    rw [← Real.exp_log hs, Real.exp_le_exp]
    linarith
  refine ⟨ha, (mul_le_mul_of_nonneg_right ha hgn).trans ?_⟩
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv] at hl
  have hh := mul_le_mul_of_nonneg_left hl hs.le
  rw [mul_sub, mul_inv_cancel₀ hs.ne'] at hh
  nlinarith


private theorem euclidean_ball_in_disk_image {z : ℂ} (hz : z ∈ unitDisk)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ball z (ρ * (1 - ‖z‖ ^ 2) / 8) ⊆
      DiskPhiInv z '' hyperbolicBall unitDisk 0 (ENNReal.ofReal ρ) := by
  let q := 1 - ‖z‖ ^ 2
  let δ := ρ * q / 8
  have hs := norm_lt_one_of_mem hz
  have hq : 0 < q := by dsimp [q]; nlinarith [norm_nonneg z]
  have hδ : δ ≤ q / 8 := by
    dsimp [δ]
    nlinarith [mul_nonneg (sub_nonneg.mpr hρ₁) hq.le]
  have hδ' : δ ≤ (1 - ‖z‖) / 4 := by
    dsimp [q] at hδ
    linarith [sq_nonneg (1 - ‖z‖)]
  intro u hu
  have hud : ‖u - z‖ < δ := by simpa [dist_eq_norm] using hu
  have hnu : ‖u‖ ≤ ‖z‖ + ‖u - z‖ := by
    simpa [add_comm] using norm_sub_norm_le u z
  have hu' : u ∈ unitDisk := mem_ball_zero_iff.mpr (by linarith)
  have hden : q / 2 ≤ ‖1 - star z * u‖ := by
    have hd := norm_sub_norm_le (1 : ℂ) (star z * u)
    rw [norm_one, norm_mul, norm_star] at hd
    have hmul := mul_le_mul_of_nonneg_left (hnu.trans (add_le_add_right hud.le _)) (norm_nonneg z)
    have hδ₀ : 0 ≤ δ := by dsimp [δ]; positivity
    have hsmall := mul_le_mul_of_nonneg_right hs.le hδ₀
    have hlow : q / 2 ≤ 1 - ‖z‖ * ‖u‖ := by
      dsimp only [q] at hδ ⊢
      nlinarith
    exact hlow.trans hd
  have hdpos : 0 < ‖1 - star z * u‖ := (half_pos hq).trans_le hden
  have hphi : ‖DiskPhi z u‖ < ρ / 4 := by
    rw [DiskPhi, norm_div, div_lt_iff₀ hdpos]
    apply hud.trans_le
    calc
      δ = (ρ / 4) * (q / 2) := by dsimp [δ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  exact ⟨DiskPhi z u, (disk_ball_norm_bounds hρ hρ₁).2 hphi,
    (DiskAutomorphisms.phi_biholomorphicPair z hz).2.2.2.2.1 hu'⟩

private theorem disk_integral_lower {z : ℂ} (hz : z ∈ unitDisk) (ξ : T)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {B : Set ℂ}
    (hB : ball z (ρ * (1 - ‖z‖ ^ 2) / 8) ⊆ B) :
    ENNReal.ofReal (Real.pi / 256 * ρ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2 / ‖ξ.val - z‖ ^ 2) ≤
      ∫⁻ u in B, ENNReal.ofReal ((‖u - ξ.val‖ ^ 2)⁻¹) ∂planeArea := by
  let δ := ρ * (1 - ‖z‖ ^ 2) / 8
  let d := ‖ξ.val - z‖
  have hs := norm_lt_one_of_mem hz
  have hξ : ‖ξ.val‖ = 1 := by
    have h := ξ.property
    change dist ξ.val (0 : ℂ) = 1 at h
    simpa [dist_eq_norm] using h
  have hd : 1 - ‖z‖ ≤ d := by
    dsimp [d]
    simpa [hξ] using norm_sub_norm_le ξ.val z
  have hd₀ : 0 < d := by linarith
  have hδ₀ : 0 ≤ δ := by
    have : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    dsimp [δ]
    positivity
  have hδ : δ ≤ (1 - ‖z‖) / 4 := by
    have ht := mul_le_mul_of_nonneg_right hρ₁ (show 0 ≤ 1 - ‖z‖ ^ 2 by
      nlinarith [norm_nonneg z])
    dsimp [δ]
    linarith [sq_nonneg (1 - ‖z‖)]
  calc
    _ = ENNReal.ofReal ((2 * d) ^ 2)⁻¹ * ENNReal.ofReal (Real.pi * δ ^ 2) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [δ, d]
      ring
    _ = ∫⁻ _ in ball z δ, ENNReal.ofReal ((2 * d) ^ 2)⁻¹ ∂planeArea := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      change _ = _ * volume (ball z δ)
      rw [Complex.volume_ball, ← ENNReal.ofReal_pow hδ₀,
        ENNReal.ofReal_mul Real.pi_nonneg]
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal, mul_comm (↑NNReal.pi : ℝ≥0∞)]
    _ ≤ ∫⁻ u in ball z δ, ENNReal.ofReal ((‖u - ξ.val‖ ^ 2)⁻¹) ∂planeArea := by
      apply setLIntegral_mono' measurableSet_ball
      intro u hu
      have hud : ‖u - z‖ < δ := by simpa [dist_eq_norm] using hu
      have hub : ‖u - ξ.val‖ ≤ ‖u - z‖ + d := by
        simpa [d, norm_sub_rev z ξ.val] using norm_sub_le_norm_sub_add_norm_sub u z ξ.val
      have huξ : u ≠ ξ.val := by
        intro he
        rw [he] at hud
        change d < δ at hud
        linarith
      have hpos : 0 < ‖u - ξ.val‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huξ)
      have hb : ‖u - ξ.val‖ ≤ 2 * d := by linarith
      apply ENNReal.ofReal_le_ofReal
      exact inv_anti₀ (by positivity) (by gcongr)
    _ ≤ _ := lintegral_mono_set hB


private theorem koebe_small_ball {V : Set ℂ} {f g : ℂ → ℂ} {x w₀ : ℂ}
    (hp : BiholomorphicPair unitDisk V f g) (hf : f 0 = x)
    (hw₀ : w₀ ∈ unitDisk) (hf₀ : f w₀ = 0)
    {a ρ : ℝ} (ha : 0 < a) (haw : a ≤ ‖w₀‖)
    (hρa : ρ ≤ a / 32) {w : ℂ} (hw : w ∈ unitDisk) (hwn : ‖w‖ < ρ) :
    ‖f w - x‖ ≤ ‖x‖ / 2 := by
  have hnorm := norm_lt_one_of_mem hw₀
  have hlow := (koebe_pair_growth hp hw₀).1
  rw [hf₀, hf, zero_sub, norm_neg] at hlow
  have hq : a / 4 ≤ ‖w₀‖ / (1 + ‖w₀‖) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hb : (1 + ‖w₀‖) ^ 2 ≤ 4 := by nlinarith [norm_nonneg w₀]
    nlinarith [mul_le_mul_of_nonneg_left hb ha.le]
  have hR := (mul_le_mul_of_nonneg_left hq (norm_nonneg (deriv f 0))).trans hlow
  have hwsmall : ‖w‖ < 1 / 2 := by linarith
  have hq' : ‖w‖ / (1 - ‖w‖) ^ 2 ≤ 4 * ρ := by
    rw [div_le_iff₀ (pow_pos (by linarith : 0 < 1 - ‖w‖) 2)]
    have hd : 1 / 4 ≤ (1 - ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
    nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ 4 * ρ by linarith [norm_nonneg w])]
  calc
    _ ≤ ‖deriv f 0‖ * (‖w‖ / (1 - ‖w‖) ^ 2) := hf ▸ (koebe_pair_growth hp hw).2
    _ ≤ ‖deriv f 0‖ * (4 * ρ) := mul_le_mul_of_nonneg_left hq' (norm_nonneg _)
    _ ≤ ‖x‖ / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hρa (norm_nonneg (deriv f 0))]

theorem chainTruncatedBall : Specs.YeChenExp.CTruncatedBall.chainTruncatedBall_type := by
  intro M hM
  let a := Real.exp (-M)
  have ha : 0 < a := Real.exp_pos _
  have ha₁ : a ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨a / 32, Real.pi * a / 256, by positivity, by positivity, ?_⟩
  intro U K r hU hr x hx hrx hg ρ hρ hρa
  change centeredGreen (U K) x ≤ ENNReal.ofReal M at hg
  change (chainChart U K '' hyperbolicBall (U K) x (ENNReal.ofReal ρ)) ⊆
    unitDisk \ chainTruncatedDisk U r K ∧
    ∀ ξ : T, ENNReal.ofReal (Real.pi * a / 256 * ρ ^ 2 *
      (centeredGreen (U K) x).toReal * chainPoissonKernel (chainChart U K x) ξ.val) ≤
      ∫⁻ u in (chainChart U K '' hyperbolicBall (U K) x (ENNReal.ofReal ρ)),
        ENNReal.ofReal ((‖u - ξ.val‖ ^ 2)⁻¹) ∂planeArea
  have hρ₁ : ρ ≤ 1 := by linarith
  have hx₀ : x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hrx
    linarith
  obtain ⟨hp, hψ₀, hz₀, hgreen⟩ := chain_chart_data hU hx hx₀
  let z := chainChart U K x
  have hz : z ∈ unitDisk := hp.2.2.2.1 hx
  have hs := norm_lt_one_of_mem hz
  have hq : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [hgreen] at hg
  obtain ⟨haz, hgq⟩ := height_bounds hM hz₀ hs hg
  let ψ := chainInverseChart U K ∘ DiskPhiInv z
  let φ := DiskPhi z ∘ chainChart U K
  have hA := DiskAutomorphisms.phi_biholomorphicPair z hz
  have hp' : BiholomorphicPair unitDisk (U K) ψ φ := pair_comp hp (pair_symm hA)
  have hψx : ψ 0 = x := by
    change chainInverseChart U K (DiskPhiInv z 0) = x
    have h : DiskPhiInv z 0 = z := by simp [DiskPhiInv]
    rw [h]
    exact hp.2.2.2.2.2 hx
  have hcc : connectedComponentIn (U K) x = U K :=
    hU.2.1.isPathConnected.isConnected.isPreconnected.connectedComponentIn hx
  have hcover : PointedDiskCover planeCharts (connectedComponentIn (U K) x) x ψ := by
    rw [hcc]
    exact ⟨plane_cover_of_pair hp', hψx⟩
  have hball : hyperbolicBall (U K) x (ENNReal.ofReal ρ) =
      ψ '' hyperbolicBall unitDisk 0 (ENNReal.ofReal ρ) :=
    hyperbolicBall_image hU.1 hcover (ENNReal.ofReal ρ)
  have hprezero : ψ (-z) = 0 := by
    change chainInverseChart U K (DiskPhiInv z (-z)) = 0
    have h : DiskPhiInv z (-z) = 0 := by simp [DiskPhiInv]
    rwa [h]
  have hchart_ball : chainChart U K '' hyperbolicBall (U K) x (ENNReal.ofReal ρ) =
      DiskPhiInv z '' hyperbolicBall unitDisk 0 (ENNReal.ofReal ρ) := by
    rw [hball, image_image]
    apply image_congr
    intro w hw
    exact hp.2.2.2.2.1 (hA.2.2.2.1 ((disk_ball_norm_bounds hρ hρ₁).1 hw).1)
  constructor
  · intro u hu
    obtain ⟨y, hy, rfl⟩ := hu
    rw [hball] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    have ⟨hwD, hwρ⟩ := (disk_ball_norm_bounds hρ hρ₁).1 hw
    have hyU := hp'.2.2.1 hwD
    refine ⟨hp.2.2.2.1 hyU, ?_⟩
    intro hu
    obtain ⟨v, hv, he⟩ := hu
    have hv' : v ∈ U K ∩ disk 0 (r / 2) := connectedComponentIn_subset _ _ hv
    have he' : v = ψ w := hp.2.2.2.2.2.injOn hv'.1 hyU he
    have hun : ‖ψ w‖ < r / 2 := by
      rw [he'] at hv'
      exact mem_ball_zero_iff.mp hv'.2
    have hko := koebe_small_ball hp' hψx (show -z ∈ unitDisk from by
      apply mem_ball_zero_iff.mpr
      simpa using hs) hprezero ha (by simpa using haz) hρa hwD hwρ
    have htri := norm_sub_norm_le x (ψ w)
    rw [norm_sub_rev] at htri
    linarith
  · intro ξ
    have hl := disk_integral_lower hz ξ hρ hρ₁
      (B := chainChart U K '' hyperbolicBall (U K) x (ENNReal.ofReal ρ)) (by
      rw [hchart_ball]
      exact euclidean_ball_in_disk_image hz hρ hρ₁)
    refine le_trans ?_ hl
    rw [hgreen, ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos hz₀.le hs.le))]
    change ENNReal.ofReal (Real.pi * a / 256 * ρ ^ 2 * (-Real.log ‖z‖) *
      ((1 - ‖z‖ ^ 2) / ‖ξ.val - z‖ ^ 2)) ≤ _
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (Real.pi / 256 * ρ ^ 2 * (1 - ‖z‖ ^ 2)) *
          (a * (-Real.log ‖z‖)) / ‖ξ.val - z‖ ^ 2 := by ring
      _ ≤ (Real.pi / 256 * ρ ^ 2 * (1 - ‖z‖ ^ 2)) *
          (1 - ‖z‖ ^ 2) / ‖ξ.val - z‖ ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgq (by positivity)) (by positivity)
      _ = _ := by ring

end YeChenExp
