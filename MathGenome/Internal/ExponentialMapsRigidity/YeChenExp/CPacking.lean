import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPacking
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CCommonCount
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.ConformalArea

noncomputable section

open Set MeasureTheory D12Complex Filter
open scoped ENNReal

namespace YeChenExp

open private density_disk disk_distance_zero_value disk_distance_lt_real_iff tanh_half_mem
  disk_norm_lt_one disk_phi_pair unitDisk_hyperbolic disk_cover_at
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
open private plane_cover_of_pair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws
open private pair_symm zero_mem_unitDisk isOpen_unitDisk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open private smallHyperbolicBall_geometry from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CCommonCount

private theorem mem_disk_zero {r : ℝ} {z : ℂ} : z ∈ disk 0 r ↔ ‖z‖ < r :=
  mem_ball_zero_iff

private theorem radial_integral {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    (∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t * (2 / (1 - t ^ 2)) ^ 2)) =
      ENNReal.ofReal (2 * r ^ 2 / (1 - r ^ 2)) := by
  let f : ℝ → ℝ := fun t => t * (2 / (1 - t ^ 2)) ^ 2
  let F : ℝ → ℝ := fun t => 2 / (1 - t ^ 2)
  have hn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) r) : 1 - t ^ 2 ≠ 0 := by
    have h : t < 1 := ht.2.trans_lt hr1
    have h' : 0 < (1 - t) * (1 + t) := mul_pos (by linarith) (by linarith [ht.1])
    nlinarith
  have hcont : ContinuousOn f (Icc 0 r) :=
    continuous_id.continuousOn.mul
      ((continuousOn_const.div (continuous_const.sub (continuous_id.pow 2)).continuousOn hn).pow 2)
  have hderiv (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) r) : HasDerivAt F (f t) t := by
    have ht' : t ∈ Icc (0 : ℝ) r := by rwa [uIcc_of_le hr] at ht
    have h := (hasDerivAt_const t (2 : ℝ)).div
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).pow 2)) (hn t ht')
    convert h using 1
    · rfl
    · dsimp [f, id]
      field_simp [hn t ht']
      ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc hr)
  rw [intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo] at hint
  change (∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (f t)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht =>
      mul_nonneg ht.1.le (sq_nonneg _))), hint]
  congr 1
  simp [F]
  field_simp [hn r ⟨hr, le_rfl⟩]
  ring

theorem hyperbolicArea_centeredDisk : Specs.YeChenExp.CPacking.hyperbolicArea_centeredDisk_type := by
  intro r hr hr1
  let B := disk 0 r
  let g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t * (2 / (1 - t ^ 2)) ^ 2)
  let W : ℂ → ℝ≥0∞ := B.indicator (hyperbolicAreaDensity unitDisk)
  change (∫⁻ z in B, hyperbolicAreaDensity unitDisk z ∂volume) = _
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  rw [← lintegral_indicator hBm,
    ← Complex.lintegral_comp_polarCoord_symm W, polarCoord_target]
  have hPolar (p : ℝ × ℝ) (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) :
      ENNReal.ofReal p.1 • W (Complex.polarCoord.symm p) =
        (Ioo 0 r).indicator g p.1 := by
    have hpos : 0 < p.1 := hp.1
    have hnorm := (Complex.norm_polarCoord_symm p).trans (abs_of_pos hpos)
    by_cases h : p.1 < r
    · have hz : Complex.polarCoord.symm p ∈ B := mem_disk_zero.mpr (hnorm ▸ h)
      have hzD : Complex.polarCoord.symm p ∈ unitDisk :=
        mem_disk_zero.mpr (hnorm ▸ h.trans hr1)
      change ENNReal.ofReal p.1 * B.indicator (hyperbolicAreaDensity unitDisk) _ = _
      rw [indicator_of_mem hz, indicator_of_mem (show p.1 ∈ Ioo 0 r from ⟨hpos, h⟩)]
      change ENNReal.ofReal p.1 * ENNReal.ofReal (hyperbolicDensity unitDisk _ ^ 2) = g p.1
      rw [density_disk hzD, hnorm, ← ENNReal.ofReal_mul hpos.le]
    · have hz : Complex.polarCoord.symm p ∉ B := fun hz => h (hnorm ▸ mem_disk_zero.mp hz)
      change ENNReal.ofReal p.1 * B.indicator (hyperbolicAreaDensity unitDisk) _ = _
      rw [indicator_of_notMem hz, mul_zero,
        indicator_of_notMem (show p.1 ∉ Ioo 0 r from fun hp => h hp.2)]
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hPolar]
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl]
  rw [setLIntegral_prod _ (by
    have hg : Measurable g := by unfold g; fun_prop
    exact ((hg.indicator measurableSet_Ioo).comp measurable_fst).aemeasurable)]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  have hg : Measurable g := by unfold g; fun_prop
  rw [lintegral_mul_const _ (hg.indicator measurableSet_Ioo),
    lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (show Ioo (0 : ℝ) r ⊆ Ioi 0 from fun _ h => h.1)]
  change (∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t * (2 / (1 - t ^ 2)) ^ 2)) *
     ENNReal.ofReal (Real.pi - -Real.pi) = _
  have hden : 0 < 1 - r ^ 2 := by
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hr1.le)]
  rw [radial_integral hr hr1, ← ENNReal.ofReal_mul (div_nonneg (by positivity) hden.le)]
  congr 1
  ring

private theorem disk_ball_eq_image {a : ℂ} (ha : a ∈ unitDisk) (s : ℝ) :
    hyperbolicBall unitDisk a (ENNReal.ofReal s) =
      DiskPhiInv a '' disk 0 (Real.tanh (s / 2)) := by
  have hc : connectedComponentIn unitDisk a = unitDisk :=
    (convex_ball (0 : ℂ) 1).isPreconnected.connectedComponentIn ha
  have hp : PointedDiskCover planeCharts (connectedComponentIn unitDisk a) a (DiskPhiInv a) := by
    rw [hc]
    exact ⟨plane_cover_of_pair (pair_symm (disk_phi_pair ha)), by simp [DiskPhiInv]⟩
  change Specs.YeChenExp.Geometry.hyperbolicBall unitDisk a (ENNReal.ofReal s) = _
  rw [hyperbolicBall_image isOpen_unitDisk hp]
  congr 1
  ext z
  exact (disk_distance_lt_real_iff).trans mem_disk_zero.symm

private theorem disk_ball_open {a : ℂ} (ha : a ∈ unitDisk) (s : ℝ) :
    IsOpen (hyperbolicBall unitDisk a (ENNReal.ofReal s)) := by
  rw [disk_ball_eq_image ha]
  have ht : disk 0 (Real.tanh (s / 2)) ⊆ unitDisk := fun _ hz =>
    mem_disk_zero.mpr ((mem_disk_zero.mp hz).trans (Real.tanh_lt_one _))
  rw [show DiskPhiInv a '' disk 0 (Real.tanh (s / 2)) =
      unitDisk ∩ DiskPhi a ⁻¹' disk 0 (Real.tanh (s / 2)) from ?_]
  · have hc : ContinuousOn (DiskPhi a) unitDisk := fun z hz =>
      ((disk_phi_pair ha).1.2 z hz).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage isOpen_unitDisk Metric.isOpen_ball
  · ext z
    have h := disk_phi_pair ha
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨h.2.2.2.1 (ht hw), ?_⟩
      change DiskPhi a (DiskPhiInv a w) ∈ disk 0 _
      rwa [h.2.2.2.2.2 (ht hw)]
    · rintro ⟨hz, hw⟩
      exact ⟨DiskPhi a z, hw, h.2.2.2.2.1 hz⟩

private theorem disk_ball_area {a : ℂ} (ha : a ∈ unitDisk) (s : ℝ) :
    (∫⁻ z in hyperbolicBall unitDisk a (ENNReal.ofReal s),
      hyperbolicAreaDensity unitDisk z ∂planeArea) =
    ∫⁻ z in disk 0 (Real.tanh (s / 2)), hyperbolicAreaDensity unitDisk z ∂planeArea := by
  let f := DiskPhiInv a
  let B := disk 0 (Real.tanh (s / 2))
  have hf := pair_symm (disk_phi_pair ha)
  have hB : B ⊆ unitDisk := fun _ hz =>
    mem_disk_zero.mpr ((mem_disk_zero.mp hz).trans (Real.tanh_lt_one _))
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  rw [disk_ball_eq_image ha, lintegral_image_eq_lintegral_abs_det_fderiv_mul planeArea hBm
    (f' := fderiv ℝ f)
    (fun z hz => ((hf.1.2 z (hB hz)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt)
    (hf.2.2.2.2.1.injOn.mono hB)]
  apply setLIntegral_congr_fun hBm
  intro z hz
  change ENNReal.ofReal |(fderiv ℝ f z).det| * hyperbolicAreaDensity unitDisk (f z) =
    hyperbolicAreaDensity unitDisk z
  have hp : PlaneHolomorphicCover
      (connectedComponentIn unitDisk z) (connectedComponentIn unitDisk (f z)) f := by
    have hc (x : ℂ) (hx : x ∈ unitDisk) : connectedComponentIn unitDisk x = unitDisk :=
      (convex_ball (0 : ℂ) 1).isPreconnected.connectedComponentIn hx
    rw [hc z (hB hz), hc (f z) (hf.2.2.1 (hB hz))]
    exact plane_cover_of_pair hf
  have hρ := hyperbolicDensity_pullback_cover isOpen_unitDisk (unitDisk_hyperbolic z (hB hz)) hp
  rw [show (fderiv ℝ f z).det = ‖deriv f z‖ ^ 2 from
    D12Complex.ConformalArea.real_jacobian unitDisk f hf.1 z (hB hz), abs_of_nonneg (sq_nonneg _)]
  change ENNReal.ofReal (‖deriv f z‖ ^ 2) *
      ENNReal.ofReal (hyperbolicDensity unitDisk (f z) ^ 2) = _
  rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_comm, ← mul_pow, hρ]
  rfl

private theorem disk_subset_centered_ball {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) :
    disk 0 (s / 8) ⊆ hyperbolicBall unitDisk 0 (ENNReal.ofReal s) := by
  intro z hz
  have hn := mem_disk_zero.mp hz
  have hzD : z ∈ unitDisk := mem_disk_zero.mpr (by linarith)
  change hyperbolicDistance unitDisk 0 z < ENNReal.ofReal s
  rw [disk_distance_zero_value hzD, ENNReal.ofReal_lt_ofReal_iff hs,
    Real.artanh_eq_half_log ⟨by linarith [norm_nonneg z], by linarith⟩]
  have hd : 0 < 1 - ‖z‖ := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (1 + ‖z‖) / (1 - ‖z‖) by positivity)
  have h' : (1 + ‖z‖) / (1 - ‖z‖) < 1 + s := by
    rw [div_lt_iff₀ hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) (norm_nonneg z)]
  linarith

private theorem disk_ball_area_lower {a : ℂ} (ha : a ∈ unitDisk) {s : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) :
    ENNReal.ofReal (Real.pi * s ^ 2 / 16) ≤
      ∫⁻ z in hyperbolicBall unitDisk a (ENNReal.ofReal s),
        hyperbolicAreaDensity unitDisk z ∂planeArea := by
  have hrle : disk 0 (s / 8) ⊆ disk 0 (Real.tanh (s / 2)) :=
    fun z hz => mem_disk_zero.mpr (disk_distance_lt_real_iff.mp
      (disk_subset_centered_ball hs hs₁ hz))
  rw [disk_ball_area ha]
  refine le_trans ?_ (lintegral_mono_set hrle)
  rw [hyperbolicArea_centeredDisk _ (by positivity) (by linarith)]
  apply ENNReal.ofReal_le_ofReal
  have hden : 0 < 1 - (s / 8) ^ 2 := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs₁)]
  apply (le_div_iff₀ hden).mpr
  calc
    _ ≤ (Real.pi * s ^ 2 / 16) * 1 :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (s / 8)]) (by positivity)
    _ = _ := by ring

private theorem disk_family_area_bound {S : Finset ℕ} {B : ℕ → Set ℂ} {D : Set ℂ}
    {w : ℂ → ℝ≥0∞} (hw : Measurable w) (hD : MeasurableSet D)
    (hm : ∀ t ∈ S, MeasurableSet (B t)) (hsub : ∀ t ∈ S, B t ⊆ D)
    {N : ℝ} (hcount : ∀ z, (by classical exact ((S.filter fun t => z ∈ B t).card : ℝ) ≤ N)) :
    (∑ t ∈ S, ∫⁻ z in B t, w z ∂planeArea) ≤
      ENNReal.ofReal N * ∫⁻ z in D, w z ∂planeArea := by
  classical
  calc
    _ = ∫⁻ z, ∑ t ∈ S, (B t).indicator w z ∂planeArea := by
      rw [lintegral_finsetSum _ (fun t ht => hw.indicator (hm t ht))]
      exact Finset.sum_congr rfl (fun t ht => (lintegral_indicator (hm t ht) w).symm)
    _ ≤ ∫⁻ z, ENNReal.ofReal N * D.indicator w z ∂planeArea := by
      apply lintegral_mono
      intro z
      have hsum : (∑ t ∈ S, (B t).indicator w z) =
          ((S.filter fun t => z ∈ B t).card : ℝ≥0∞) * w z := by
        simp only [Set.indicator_apply]
        rw [← Finset.sum_filter]
        simp [nsmul_eq_mul]
      change (∑ t ∈ S, (B t).indicator w z) ≤ ENNReal.ofReal N * D.indicator w z
      rw [hsum]
      by_cases hz : z ∈ D
      · rw [indicator_of_mem hz]
        have h := ENNReal.ofReal_le_ofReal (hcount z)
        rw [ENNReal.ofReal_natCast] at h
        gcongr
      · have h : (S.filter fun t => z ∈ B t) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun t ht hzt => hz (hsub t ht hzt)
        simp [h, hz]
    _ = _ := by rw [lintegral_const_mul _ (hw.indicator hD), lintegral_indicator hD]

private theorem disk_packing {S : Finset ℕ} {z : ℕ → ℂ} {κ θ b N : ℝ}
    (hκ : 0 < κ) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hs : κ * θ ≤ 1) (hb : 0 < b) (hb₁ : b ≤ 1) (hN : 0 ≤ N)
    (hz : ∀ t ∈ S, z t ∈ unitDisk)
    (hinside : ∀ t ∈ S,
      hyperbolicBall unitDisk (z t) (ENNReal.ofReal (κ * θ)) ⊆ disk 0 (1 - b * θ / 2))
    (hcount : ∀ w : ℂ, (by
      classical
      exact ((S.filter fun t =>
        w ∈ hyperbolicBall unitDisk (z t) (ENNReal.ofReal (κ * θ))).card : ℝ) ≤ N)) :
    (S.card : ℝ) ≤ (128 / (b * κ ^ 2)) * θ⁻¹ ^ 3 * N := by
  classical
  let r := 1 - b * θ / 2
  let B := fun t => hyperbolicBall unitDisk (z t) (ENNReal.ofReal (κ * θ))
  let w : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal ((2 / (1 - ‖x‖ ^ 2)) ^ 2)
  have hw : Measurable w := by unfold w; fun_prop
  have hbr : b * θ ≤ 1 := (mul_le_mul_of_nonneg_left hθ₁ hb.le).trans (by simpa using hb₁)
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hr₁ : r < 1 := by dsimp [r]; linarith [mul_pos hb hθ]
  have hrd : disk 0 r ⊆ unitDisk := fun _ hx =>
    mem_disk_zero.mpr ((mem_disk_zero.mp hx).trans hr₁)
  have hwEq (s : Set ℂ) (hm : MeasurableSet s) (hsub : s ⊆ unitDisk) :
      (∫⁻ x in s, w x ∂planeArea) = ∫⁻ x in s, hyperbolicAreaDensity unitDisk x ∂planeArea := by
    apply setLIntegral_congr_fun hm
    intro x hx
    change w x = ENNReal.ofReal (hyperbolicDensity unitDisk x ^ 2)
    rw [density_disk (hsub hx)]
  have hBm : ∀ t ∈ S, MeasurableSet (B t) :=
    fun t ht => (disk_ball_open (hz t ht) _).measurableSet
  have hDm : MeasurableSet (disk 0 r) := Metric.isOpen_ball.measurableSet
  have hlower : ∀ t ∈ S, ENNReal.ofReal (Real.pi * (κ * θ) ^ 2 / 16) ≤
      ∫⁻ x in B t, w x ∂planeArea := fun t ht => by
    rw [hwEq _ (hBm t ht) ((hinside t ht).trans hrd)]
    exact disk_ball_area_lower (hz t ht) (mul_pos hκ hθ) hs
  have hupper : (∫⁻ x in disk 0 r, w x ∂planeArea) ≤
      ENNReal.ofReal (8 * Real.pi / (b * θ)) := by
    rw [hwEq _ hDm hrd, hyperbolicArea_centeredDisk r hr hr₁]
    have hden : 0 < 1 - r ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hr₁) (show 0 < 1 + r by linarith)]
    have hden' : b * θ / 2 ≤ 1 - r ^ 2 := by
      have := mul_le_mul_of_nonneg_left hr₁.le hr
      dsimp [r] at *
      linarith
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 4 * Real.pi / (1 - r ^ 2) := by
        apply div_le_div_of_nonneg_right _ hden.le
        simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left (show r ^ 2 ≤ 1 by nlinarith)
            (show 0 ≤ 4 * Real.pi by positivity))
      _ ≤ 4 * Real.pi / (b * θ / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden'
      _ = _ := by ring
  have h := calc
    (∑ _t ∈ S, ENNReal.ofReal (Real.pi * (κ * θ) ^ 2 / 16)) ≤
        ∑ t ∈ S, ∫⁻ x in B t, w x ∂planeArea := Finset.sum_le_sum hlower
    _ ≤ ENNReal.ofReal N * ∫⁻ x in disk 0 r, w x ∂planeArea :=
      disk_family_area_bound hw hDm hBm hinside hcount
    _ ≤ ENNReal.ofReal N * ENNReal.ofReal (8 * Real.pi / (b * θ)) := by gcongr
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul hN, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have hpos : 0 < Real.pi * (κ * θ) ^ 2 / 16 := by positivity
  calc
    (S.card : ℝ) ≤ (N * (8 * Real.pi / (b * θ))) / (Real.pi * (κ * θ) ^ 2 / 16) :=
      (le_div_iff₀ hpos).mpr h
    _ = _ := by field_simp [hb.ne', hθ.ne', hκ.ne', Real.pi_ne_zero]; ring

theorem commonDomain_packing : Specs.YeChenExp.CPacking.commonDomain_packing_type := by
  classical
  intro a b ha hb
  obtain ⟨κ₁, hκ₁, hc⟩ := commonDomain_multiplicity a ha
  obtain ⟨G, hG, hg⟩ := smallHyperbolicBall_geometry
  have hGp : 0 < G := zero_lt_one.trans_le hG
  let κ₀ := min κ₁ (1 / (8 * G))
  refine ⟨κ₀, lt_min hκ₁ (by positivity), ?_⟩
  intro κ hκ hκle M hM
  have hκ₁' := hκle.trans (min_le_left _ _)
  have hκG : G * κ ≤ 1 / 8 := by
    have := (le_div_iff₀ (show 0 < 8 * G by positivity)).mp (hκle.trans (min_le_right _ _))
    linarith
  obtain ⟨K, hK, hcount⟩ := hc M hM
  let d := min b 1
  have hd : 0 < d := lt_min hb zero_lt_one
  have hd₁ : d ≤ 1 := min_le_right _ _
  let C := 128 / (d * κ ^ 2) * K
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro c Γ x q m lo hi lo' hi' η θ C₀ V S ψ φ hη hshort hlo hhi' hhi hratio hS
    hV hVc hproper hpair hθ hθ₁ hC₀ hmarks hgap
  let y := Specs.YeChenExp.CPuzzleDef.lagPoint c x q
  let z := φ ∘ y
  have hz (t : ℕ) (ht : t ∈ S) : z t ∈ unitDisk :=
    hpair.2.2.2.1 (hmarks t ht).2.1
  have hsz : 0 < κ * θ := mul_pos hκ hθ
  have hκθ : κ * θ ≤ 1 / 2 := by
    have hκa : κ ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_right hG hκ.le
      linarith
    have := mul_le_mul_of_nonneg_left hθ₁ hκ.le
    linarith
  have hdiscR (u : ℂ) (hu : u ∈ unitDisk) : IsRiemannComponent unitDisk u := by
    apply isRiemannComponent_of_domain isOpen_unitDisk _ _ hu
    · let : ContractibleSpace (↥unitDisk) := Metric.contractibleSpace_ball zero_lt_one
      exact inferInstanceAs (SimplyConnectedSpace (↥unitDisk))
    · intro he
      have hone : (1 : ℂ) ∈ unitDisk := he ▸ mem_univ _
      have := disk_norm_lt_one hone
      simp at this
  have hinside (t : ℕ) (ht : t ∈ S) :
      hyperbolicBall unitDisk (z t) (ENNReal.ofReal (κ * θ)) ⊆ disk 0 (1 - d * θ / 2) := by
    intro w hw
    obtain ⟨_, _, _, hdist⟩ := hg (hdiscR _ (hz t ht)) hsz hκθ hw
    have hrad : conformalRadius unitDisk (z t) = 1 - ‖z t‖ ^ 2 :=
      conformalRadius_unitDisk (hz t ht)
    rw [hrad] at hdist
    have hn := disk_norm_lt_one (hz t ht)
    have hden : 0 ≤ 1 - ‖z t‖ ^ 2 := by
      nlinarith [mul_nonneg (norm_nonneg (z t)) (sub_nonneg.mpr hn.le)]
    have hGθ : G * (κ * θ) ≤ 1 / 8 := by
      have := mul_le_mul_of_nonneg_right hκG hθ.le
      nlinarith
    have hdisp : ‖z t - w‖ ≤ (1 - ‖z t‖) / 4 := by
      refine hdist.trans ((mul_le_mul_of_nonneg_right hGθ hden).trans ?_)
      nlinarith [sq_nonneg (‖z t‖ - 1)]
    have hsum := norm_add_le (z t) (w - z t)
    rw [show z t + (w - z t) = w by abel, norm_sub_rev w (z t)] at hsum
    have hg' : d * θ ≤ b * θ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hθ.le
    have hgap' : ‖z t‖ ≤ 1 - b * θ := hgap t ht
    exact mem_disk_zero.mpr (by linarith [show 0 < d * θ from mul_pos hd hθ])
  have hVhyp (v : ℂ) (hv : v ∈ V) : IsHyperbolicComponent V v := by
    have hcomp : connectedComponentIn V v = V :=
      hVc.isPathConnected.isConnected.isPreconnected.connectedComponentIn hv
    refine ⟨hV, ?_⟩
    rw [hcomp]
    have hv' := hpair.2.2.2.1 hv
    refine ⟨ψ ∘ DiskPhiInv (φ v), ?_⟩
    have hp := disk_cover_at (plane_cover_of_pair hpair) hv'
    exact ⟨hp.1, hp.2.trans (hpair.2.2.2.2.2 hv)⟩
  have hmult : ∀ w, ((S.filter fun t =>
      w ∈ hyperbolicBall unitDisk (z t) (ENNReal.ofReal (κ * θ))).card : ℝ) ≤
        K * Real.log (C₀ / θ) := by
    intro w
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
      (hcount c Γ x q m lo hi lo' hi' η θ κ C₀ V S hη hshort hlo hhi' hhi hratio hS
        hV hVc hproper hθ hθ₁ hκ hκ₁' hC₀ hmarks (ψ w))
    intro t ht
    obtain ⟨htS, htB⟩ := Finset.mem_filter.mp ht
    have he := hyperbolicDistance_contract hpair.1 hpair.2.2.1 unitDisk_hyperbolic hVhyp
      (x := z t) (y := w)
    rw [show ψ (z t) = y t from hpair.2.2.2.2.2 (hmarks t htS).2.1] at he
    exact Finset.mem_filter.mpr ⟨htS, he.trans_lt htB⟩
  have hlog : 0 ≤ Real.log (C₀ / θ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hθ, one_mul]
    exact hθ₁.trans ((Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)).trans hC₀)
  have h := disk_packing hκ hθ hθ₁ (hκθ.trans (by norm_num)) hd hd₁
    (mul_nonneg hK.le hlog) hz hinside hmult
  convert h using 1
  dsimp [C]
  ring

end YeChenExp
