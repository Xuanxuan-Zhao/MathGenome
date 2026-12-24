import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M133
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MFirstRestrictions
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MCutoffEnergy
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MHorizontal
import Batteries.Tactic.OpenPrivate

noncomputable section

open Function Set Metric MeasureTheory
open scoped ENNReal BigOperators

namespace YeChenExp

open private pair_comp from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open private orbitNorm_pos from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MGaps
open private radius_le iterate_along_restrictions from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MFirstRestrictions
open private leftHalfPlane_pair leftHalfPlane_open leftHalfPlane_convex pair_cover from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MHorizontal
open private disk_distance_lt_real_iff distance_lt_top_mem_component disk_distance_zero_value from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic

private def entryRadius (s : ℝ) : ℝ≥0∞ :=
  if s = 1 then ⊤ else ENNReal.ofReal (2 * Real.artanh s)

private theorem entryRadius_pos {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) :
    0 < entryRadius s := by
  by_cases h : s = 1
  · simp [entryRadius, h]
  · rw [entryRadius, ite_eq_right h, ENNReal.ofReal_pos]
    exact mul_pos (by norm_num) (Real.artanh_pos ⟨hs, lt_of_le_of_ne hs₁ h⟩)

private theorem entryRadius_disk {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) :
    hyperbolicBall unitDisk 0 (entryRadius s) = ball 0 s := by
  ext z
  change hyperbolicDistance unitDisk 0 z < entryRadius s ↔ z ∈ ball 0 s
  by_cases h : s = 1
  · subst s
    rw [entryRadius, ite_eq_left rfl]
    exact ⟨fun hz => connectedComponentIn_subset _ _ (distance_lt_top_mem_component hz),
      fun hz => (disk_distance_zero_value hz).symm ▸ ENNReal.ofReal_lt_top⟩
  · rw [entryRadius, ite_eq_right h, disk_distance_lt_real_iff]
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [Real.tanh_artanh ⟨by linarith, lt_of_le_of_ne hs₁ h⟩, mem_ball_zero_iff]

private theorem entryRadius_bounds {s d d₀ C : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (hd₀ : 0 < d₀) (hd : d₀ ≤ d) (hC : 0 < C) (hloss : -Real.log s ≤ C / d) :
    ENNReal.ofReal (Real.exp (-(C / d₀))) ≤ entryRadius s ∧
      ENNReal.ofReal (Real.log (d / C)) ≤ entryRadius s := by
  have hd' := hd₀.trans_le hd
  by_cases h : s = 1
  · simp [entryRadius, h]
  rw [entryRadius, ite_eq_right h]
  have hsub : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs₁ h)
  have hradius : 2 * Real.artanh s = Real.log (1 + s) - Real.log (1 - s) := by
    rw [Real.artanh_eq_half_log ⟨by linarith, hs₁⟩,
      Real.log_div (by positivity) hsub.ne']
    ring
  have hsRadius : s ≤ 2 * Real.artanh s := by
    rw [hradius]
    have hlog := Real.log_le_sub_one_of_pos hsub
    have hplus : 0 ≤ Real.log (1 + s) := Real.log_nonneg (by linarith)
    linarith
  constructor
  · apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ hsRadius
    rw [← Real.exp_log hs, Real.exp_le_exp]
    have hdiv : C / d ≤ C / d₀ := div_le_div_of_nonneg_left hC.le hd₀ hd
    linarith
  · apply ENNReal.ofReal_le_ofReal
    have hgap : 1 - s ≤ C / d := by
      linarith [Real.log_le_sub_one_of_pos hs]
    have hlog := Real.log_le_log hsub hgap
    rw [Real.log_div hC.ne' hd'.ne'] at hlog
    rw [Real.log_div hd'.ne' hC.ne', hradius]
    linarith [Real.log_nonneg (show 1 ≤ 1 + s by linarith)]

private theorem cutoffStripWidth_pos {d₀ : ℝ} (hd₀ : 0 < d₀) :
    0 < cutoffStripWidth d₀ := lt_min (by norm_num) (by positivity)

/-- Rescale the preceding disk and rotate so that the contact point lies at the real ratio. -/
private theorem restriction_energy {a κ d₀ R s : ℝ} {g : ℂ → ℂ}
    (hd₀ : 0 < d₀) (hd : d₀ ≤ κ - a) (hs : 0 < s) (hsR : s ≤ R)
    (hg : UnivalentOn (ball 0 R) g) (hmark : Real.exp (-a) ≤ ‖g 0‖)
    (hcontact : s < R → ∃ v : ℂ, ‖v‖ = s ∧ ‖g v‖ = Real.exp (-κ))
    (homit : ∃ p ∈ closedBall (0 : ℂ) (Real.exp (-κ)), p ∉ g '' ball 0 R) :
    let q := s / R
    ENNReal.ofReal (cutoffStripWidth d₀ * (1 - q) / (2 * q)) ≤
      ∫⁻ z in g '' ball 0 R, logCutoffEnergyDensity a κ z ∂planeArea := by
  dsimp only
  have hR := hs.trans_le hsR
  rcases eq_or_lt_of_le hsR with rfl | hlt
  · simp [hR.ne']
  obtain ⟨v, hv, hgv⟩ := hcontact hlt
  obtain ⟨p, hp, hp'⟩ := homit
  let L : ℂ → ℂ := fun z => (v / (s : ℂ) * (R : ℂ)) * z
  have hfactor : ‖v / (s : ℂ) * (R : ℂ)‖ = R := by
    rw [norm_mul, norm_div, hv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hs.le, Real.norm_of_nonneg hR.le, div_self hs.ne', one_mul]
  have hne : v / (s : ℂ) * (R : ℂ) ≠ 0 := norm_pos_iff.mp (by rwa [hfactor])
  have hnorm (z : ℂ) : ‖L z‖ = R * ‖z‖ := by
    simp only [L, norm_mul, hfactor]
  have hmem (z : ℂ) : L z ∈ ball 0 R ↔ z ∈ unitDisk := by
    change L z ∈ ball 0 R ↔ z ∈ ball 0 1
    rw [mem_ball_zero_iff, mem_ball_zero_iff, hnorm]
    simpa only [mul_one] using
      (mul_lt_mul_iff_right₀ hR : R * ‖z‖ < R * 1 ↔ ‖z‖ < 1)
  have himage : L '' unitDisk = ball 0 R := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (hmem w).mpr hw
    · intro hz
      have he : L (z / (v / (s : ℂ) * (R : ℂ))) = z := by
        dsimp [L]
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hne]
      exact ⟨_, (hmem _).mp (he.symm ▸ hz), he⟩
  have hLq : L ((s / R : ℝ) : ℂ) = v := by
    dsimp [L]
    rw [Complex.ofReal_div, mul_assoc, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hR.ne'),
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]
  have hu : UnivalentOn unitDisk (g ∘ L) := by
    refine ⟨⟨isOpen_ball, fun z hz => (hg.1.2 _ ((hmem z).mpr hz)).comp z (by fun_prop)⟩, ?_⟩
    intro z hz w hw he
    exact mul_left_cancel₀ hne (hg.2 ((hmem z).mpr hz) ((hmem w).mpr hw) he)
  rw [← himage, ← image_comp]
  apply logCutoff_imageEnergy hd₀ hd hu
  · rwa [image_comp, himage]
  · exact mem_closedBall_zero_iff.mp hp
  · exact div_pos hs hR
  · exact (div_lt_one hR).mpr hlt
  · simpa [L] using hmark
  · change ‖g (L ((s / R : ℝ) : ℂ))‖ = Real.exp (-κ)
    rwa [hLq]

private theorem summed_restriction_energy {a κ d₀ : ℝ} {n : ℕ} {s : ℕ → ℝ} {g : ℕ → ℂ → ℂ}
    (hd₀ : 0 < d₀) (hd : d₀ ≤ κ - a)
    (hs : ∀ j < n, 0 < s j ∧ s j ≤ s (j + 1))
    (hg : ∀ j < n, UnivalentOn (ball 0 (s (j + 1))) (g j))
    (hmark : ∀ j < n, Real.exp (-a) ≤ ‖g j 0‖)
    (hcontact : ∀ j < n, s j < s (j + 1) →
      ∃ v : ℂ, ‖v‖ = s j ∧ ‖g j v‖ = Real.exp (-κ))
    (homit : ∀ j < n, ∃ p ∈ closedBall (0 : ℂ) (Real.exp (-κ)), p ∉ g j '' ball 0 (s (j + 1)))
    (hdis : ∀ j < n, ∀ k < n, j ≠ k → Disjoint (g j '' ball 0 (s (j + 1)))
      (g k '' ball 0 (s (k + 1)))) :
    let q := fun j => s j / s (j + 1)
    (∑ j ∈ Finset.range n, (1 - q j) / q j) ≤
      (4 * Real.pi / cutoffStripWidth d₀) / (κ - a) := by
  let q := fun j => s j / s (j + 1)
  let Ω := fun j => g j '' ball 0 (s (j + 1))
  let E := logCutoffEnergyDensity a κ
  let η := cutoffStripWidth d₀
  have hη : 0 < η := cutoffStripWidth_pos hd₀
  have hq (j : ℕ) (hj : j < n) : 0 < q j ∧ q j ≤ 1 := by
    have hR := (hs j hj).1.trans_le (hs j hj).2
    exact ⟨div_pos (hs j hj).1 hR, (div_le_one hR).mpr (hs j hj).2⟩
  -- The first positive entry times make these pre-restriction images disjoint.
  have hsum :
      (∑ j ∈ Finset.range n, ENNReal.ofReal (η * (1 - q j) / (2 * q j))) ≤
        ENNReal.ofReal (2 * Real.pi / (κ - a)) := calc
    _ ≤ ∑ j ∈ Finset.range n, ∫⁻ z in Ω j, E z ∂planeArea := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      exact restriction_energy hd₀ hd (hs j hj').1 (hs j hj').2 (hg j hj')
        (hmark j hj') (hcontact j hj') (homit j hj')
    _ = ∫⁻ z in ⋃ j ∈ (Finset.range n : Finset ℕ), Ω j, E z ∂planeArea := by
      symm
      apply lintegral_biUnion_finset
      · intro j hj k hk hjk
        exact hdis j (Finset.mem_range.mp hj) k (Finset.mem_range.mp hk) hjk
      · intro j hj
        obtain ⟨hh, hi⟩ := hg j (Finset.mem_range.mp hj)
        exact isOpen_ball.measurableSet.image_of_continuousOn_injOn
          (fun z hz => (hh.2 z hz).continuousAt.continuousWithinAt) hi
    _ ≤ ∫⁻ z, E z ∂planeArea := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := logCutoff_totalEnergy (by linarith)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j hj => by
    obtain ⟨hp, hle⟩ := hq j (Finset.mem_range.mp hj)
    exact div_nonneg (mul_nonneg hη.le (sub_nonneg.mpr hle)) (by positivity))] at hsum
  have hreal := (ENNReal.ofReal_le_ofReal_iff
    (show 0 ≤ 2 * Real.pi / (κ - a) from div_nonneg (by positivity) (by linarith))).mp hsum
  have hfactor (j : ℕ) : η * (1 - q j) / (2 * q j) = (η / 2) * ((1 - q j) / q j) := by ring
  simp_rw [hfactor, ← Finset.mul_sum] at hreal
  change (∑ j ∈ Finset.range n, (1 - q j) / q j) ≤ (4 * Real.pi / η) / (κ - a)
  rw [mul_comm (η / 2), ← le_div_iff₀ (show 0 < η / 2 by positivity)] at hreal
  convert hreal using 1
  ring

private theorem restriction_log_loss {n : ℕ} {s : ℕ → ℝ} (hsn : s n = 1)
    (hs : ∀ j < n, 0 < s j ∧ s j ≤ s (j + 1)) :
    let q := fun j => s j / s (j + 1);
    -Real.log (s 0) ≤ ∑ j ∈ Finset.range n, (1 - q j) / q j := by
  let q := fun j => s j / s (j + 1)
  have he (j : ℕ) (hj : j < n) :
      Real.log (s (j + 1)) - Real.log (s j) ≤ (1 - q j) / q j := by
    have hp := (hs j hj).1
    have hnext := hp.trans_le (hs j hj).2
    have hq : 0 < q j := div_pos hp hnext
    rw [← neg_sub, ← Real.log_div hp.ne' hnext.ne', ← Real.log_inv]
    convert Real.log_le_sub_one_of_pos (inv_pos.mpr hq) using 1
    rw [sub_div, div_self hq.ne', one_div]
  change -Real.log (s 0) ≤ ∑ j ∈ Finset.range n, (1 - q j) / q j
  calc
    _ = ∑ j ∈ Finset.range n, (Real.log (s (j + 1)) - Real.log (s j)) := by
      rw [Finset.sum_range_sub (fun j => Real.log (s j)) n, hsn, Real.log_one, zero_sub]
    _ ≤ _ := Finset.sum_le_sum fun j hj => he j (Finset.mem_range.mp hj)

private theorem entry_affine_pair (h B b : ℝ) (hB : 0 < B) :
    D12Complex.BiholomorphicPair leftHalfPlane {z : ℂ | z.re < h}
      (fun z => (h : ℂ) + (B : ℂ) * z + Complex.I * (b : ℂ))
      (fun z => (z - (h : ℂ) - Complex.I * (b : ℂ)) / (B : ℂ)) := by
  have hBC : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
  refine ⟨⟨leftHalfPlane_open, fun z _ => by fun_prop⟩,
    ⟨isOpen_lt Complex.continuous_re continuous_const, fun z _ => by fun_prop⟩, ?_, ?_, ?_, ?_⟩
  · intro z hz
    change z.re < 0 at hz
    change ((h : ℂ) + (B : ℂ) * z + Complex.I * (b : ℂ)).re < h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
    linarith [mul_neg_of_pos_of_neg hB hz]
  · intro z hz
    change z.re < h at hz
    change (((z - (h : ℂ) - Complex.I * (b : ℂ)) / (B : ℂ))).re < 0
    simpa [Complex.div_ofReal_re, Complex.mul_re] using div_neg_of_neg_of_pos (sub_neg.mpr hz) hB
  · intro z _
    apply (div_eq_iff hBC).mpr
    ring
  · intro z _
    field_simp
    ring

theorem first_entry_horizontal_chart : Specs.YeChenExp.M133.first_entry_horizontal_chart_type := by
  intro c x n κ hc hx hn a T ha hT d r
  let k := n - 1
  let w := (f c)^[k] x
  let h := -κ - Real.log ‖(c : ℂ)‖
  let B := T - κ
  have hB : 0 < B := sub_pos.mpr hT
  have hw : h - w.re = B := by
    change h - w.re = T - κ
    have hn' : n = k + 1 := by omega
    have he : T = -Real.log ‖(f c) w‖ := by
      change -Real.log ‖(f c)^[n] x‖ = _
      rw [hn', iterate_succ_apply']
    rw [he, f, norm_mul, Complex.norm_exp,
      Real.log_mul (norm_ne_zero_iff.mpr c.property) (Real.exp_ne_zero _), Real.log_exp]
    unfold h
    ring
  let L : ℂ → ℂ := fun z => (h : ℂ) + (B : ℂ) * z + Complex.I * (w.im : ℂ)
  have hLmark : L (-1) = w := by
    apply Complex.ext
    · simp [L, Complex.mul_re]
      linarith
    · simp [L, Complex.mul_im]
  obtain ⟨p, q, hp, hp0, _⟩ := leftHalfPlane_pair (-1) (by
    change (-1 : ℂ).re < 0
    norm_num)
  have hψ := pair_comp (entry_affine_pair h B w.im hB) hp
  have hψ0 : (L ∘ p) 0 = w := by simpa only [comp_apply, hp0] using hLmark
  obtain ⟨s, g, hsn, hlast, hres, hlink, _, hdis, homit⟩ :=
    first_entry_restrictions c x n κ _ _ hc hx hn ha hT hψ hψ0
  have hs (j : ℕ) (hj : j < n) : 0 < s j ∧ s j ≤ s (j + 1) :=
    ⟨(hres j hj).1, (hres j hj).2.1⟩
  have hmono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : s i ≤ s j :=
    radius_le (N := k) (fun j hj => (hs j (by omega)).2) hij (by omega)
  have hs0 := (hs 0 hn).1
  have hs1 : s 0 ≤ 1 := hsn ▸ hmono (Nat.zero_le _) le_rfl
  let S := entryRadius (s 0)
  let U := horizontalChartDomain S
  have hm : (-1 : ℂ) ∈ leftHalfPlane := by change (-1 : ℂ).re < 0; norm_num
  have hcomponent := leftHalfPlane_convex.isPreconnected.connectedComponentIn hm
  have hcover : PointedDiskCover planeCharts (connectedComponentIn leftHalfPlane (-1)) (-1) p := by
    rw [hcomponent]
    exact ⟨pair_cover hp, hp0⟩
  have hU : U = p '' ball 0 (s 0) :=
    (hyperbolicBall_image leftHalfPlane_open hcover S).trans (congrArg (p '' ·)
      (entryRadius_disk hs0 hs1))
  have hUsub : U ⊆ leftHalfPlane := by
    rw [hU]
    exact image_subset_iff.mpr (hp.2.2.1.mono_left (ball_subset_ball hs1))
  have hUopen : IsOpen U := by
    have he : U = leftHalfPlane ∩ q ⁻¹' ball 0 (s 0) := by
      ext z
      constructor
      · intro hz
        refine ⟨hUsub hz, ?_⟩
        rw [hU] at hz
        obtain ⟨v, hv, rfl⟩ := hz
        change q (p v) ∈ ball 0 (s 0)
        rw [hp.2.2.2.2.1 (ball_subset_ball hs1 hv)]
        exact hv
      · rintro ⟨hz, hv⟩
        rw [hU]
        exact ⟨q z, hv, hp.2.2.2.2.2 hz⟩
    rw [he]
    have hqc : ContinuousOn q leftHalfPlane := fun z hz =>
      (hp.2.1.2 z hz).continuousAt.continuousWithinAt
    exact hqc.isOpen_inter_preimage leftHalfPlane_open isOpen_ball
  have hqU : MapsTo q U (ball 0 (s 0)) := by
    rw [hU]
    rintro z ⟨v, hv, rfl⟩
    rw [hp.2.2.2.2.1 (ball_subset_ball hs1 hv)]
    exact hv
  have hqm : q (-1) = 0 :=
    hp0 ▸ hp.2.2.2.2.1 (mem_ball_self zero_lt_one)
  -- The common disk lies inside every restriction, so all iterated lifts use it.
  let P := g 0 ∘ q
  have hiter (j : ℕ) (hj : j < n) (z : ℂ) (hz : z ∈ U) :
      (f c)^[j] (P z) = g j (q z) := by
    have hv : q z ∈ ball (0 : ℂ) (s (0 + 1)) :=
      ball_subset_ball (hs 0 hn).2 (hqU hz)
    simpa [P] using iterate_along_restrictions (N := k)
      (fun i hi => (hs i (by omega)).2) (fun i hi => hlink i (by omega)) hv j (by omega)
  have hmaps (j : ℕ) (hj : j < n) : MapsTo q U (ball 0 (s (j + 1))) :=
    fun z hz => ball_subset_ball (hmono (Nat.zero_le _) (by omega)) (hqU hz)
  have hu (j : ℕ) (hj : j < n) : UnivalentOn U ((f c)^[j] ∘ P) := by
    have hg := (hres j hj).2.2.1
    have hl : UnivalentOn U (g j ∘ q) := by
      refine ⟨⟨hUopen, fun z hz => (hg.1.2 _ (hmaps j hj hz)).comp z
        (hp.2.1.2 _ (hUsub hz))⟩, ?_⟩
      intro u hu v hv he
      have heq := hg.2 (hmaps j hj hu) (hmaps j hj hv) he
      simpa only [hp.2.2.2.2.2 (hUsub hu), hp.2.2.2.2.2 (hUsub hv)] using congrArg p heq
    refine ⟨⟨hUopen, fun z hz => ?_⟩, ?_⟩
    · exact (hl.1.2 z hz).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUopen.mem_nhds hz, hiter j hj⟩)
    · intro u hu v hv he
      apply hl.2 hu hv
      simpa only [comp_apply, hiter j hj u hu, hiter j hj v hv] using he
  let A : HorizontalChart c x :=
    { k := k
      h := h
      S := S
      P := P
      radius_pos := entryRadius_pos hs0 hs1
      univalent := by simpa using hu 0 hn
      mark := by simpa [P, hqm] using (hres 0 hn).2.2.2.1
      lift_eq := by
        intro z hz
        change (f c)^[k] (P z) =
          (h : ℂ) + ((h - w.re : ℝ) : ℂ) * z + Complex.I * (w.im : ℂ)
        rw [hiter k (by omega) z hz, hlast (ball_subset_ball hs1 (hqU hz))]
        change L (p (q z)) = _
        rw [hp.2.2.2.2.2 (hUsub hz)]
        rw [hw] }
  refine ⟨A, s, rfl, rfl, hw, hsn, hs, rfl, ?_, ?_, restriction_log_loss hsn hs, ?_⟩
  · intro j hj
    refine ⟨hu j hj, fun z hz => ?_⟩
    change (f c)^[j] (P z) ∉ closedBall (0 : ℂ) r
    rw [hiter j hj z hz, mem_closedBall_zero_iff, not_le]
    exact (hres j hj).2.2.2.2.1 _ (ball_subset_ball (hmono (Nat.zero_le _) hj.le) (hqU hz))
  · intro j hj l hl hjl
    have hsub (i : ℕ) (hi : i < n) :
        (((f c)^[i] ∘ P) '' U) ⊆ g i '' ball 0 (s (i + 1)) := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨q z, hmaps i hi hz, (hiter i hi z hz).symm⟩
    exact (hdis j hj l hl hjl).mono (hsub j hj) (hsub l hl)
  · intro d₀ hd₀ hd C
    have hmark (j : ℕ) (hj : j < n) : Real.exp (-a) ≤ ‖g j 0‖ := by
      rw [(hres j hj).2.2.2.1]
      have hle : orbitLogModulus c j x ≤ priorLogMax c n x := by
        unfold priorLogMax
        have hjmem : orbitLogModulus c j x ∈
            (Finset.range n).image (fun i => orbitLogModulus c i x) :=
          Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
        exact Finset.le_max' _ _ (Finset.mem_insert_of_mem hjmem)
      change -Real.log ‖(f c)^[j] x‖ ≤ a at hle
      change Real.exp (-a) ≤ ‖(f c)^[j] x‖
      rw [← Real.exp_log (orbitNorm_pos c.property hx j)]
      exact Real.exp_le_exp.mpr (by linarith)
    have henergy := summed_restriction_energy hd₀ hd hs
      (fun j hj => (hres j hj).2.2.1) hmark
      (fun j hj => (hres j hj).2.2.2.2.2.2) homit hdis
    refine ⟨henergy, entryRadius_bounds hs0 hs1 hd₀ hd ?_
      ((restriction_log_loss hsn hs).trans henergy)⟩
    exact div_pos (by positivity) (cutoffStripWidth_pos hd₀)

end YeChenExp
