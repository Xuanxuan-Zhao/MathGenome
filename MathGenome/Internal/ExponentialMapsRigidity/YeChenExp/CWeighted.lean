import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CWeighted
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CTelescope
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section

open Set Function MeasureTheory D12Complex Metric
open scoped BigOperators ENNReal ComplexConjugate

namespace YeChenExp


open private norm_difference_identity from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.DiskAutomorphisms
open private density_disk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
open private ball_simplyConnected ball_proper from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
open private weightedArea_aemeasurable from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CMass
open private iterate_lagPoint iterate_exponential_ne_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef

private theorem norm_lt_one_of_mem {z : ℂ} (hz : z ∈ 𝔻) : ‖z‖ < 1 :=
  mem_ball_zero_iff.mp hz

private theorem mem_unit_of_norm {z : ℂ} (hz : ‖z‖ < 1) : z ∈ 𝔻 :=
  mem_ball_zero_iff.mpr hz

private theorem log_norm_lower {r : ℝ} (hr : 0 < r) :
    (1 - r ^ 2) / 2 ≤ -Real.log r := by
  have h := Real.log_le_sub_one_of_pos hr
  nlinarith [sq_nonneg (1 - r)]

private theorem phi_norm_identity {w z : ℂ} (hw : w ∈ 𝔻) (hz : z ∈ 𝔻) :
    (1 - ‖DiskPhi w z‖ ^ 2) * ‖1 - star w * z‖ ^ 2 =
      (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  have hn := norm_ne_zero_iff.mpr (DiskAutomorphisms.denominator_ne_zero w hw z hz)
  rw [DiskPhi, norm_div, div_pow, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hn), one_mul]
  exact norm_difference_identity w z

/-- A disk of radius `t` near the radial boundary point of the mark gives
a weighted mass of order `(height/t)^p`. -/
private theorem disk_weighted_lower {p t : ℝ} (hp : 0 < p) (ht : 0 < t) (htq : t ≤ 1 / 4)
    {w : ℂ} (hw : w ∈ 𝔻) (hd : 1 - ‖w‖ ≤ t) :
    ENNReal.ofReal ((Real.pi / 9 * (1 / 64 : ℝ) ^ p) * ((-Real.log ‖w‖) / t) ^ p) ≤
      greenWeightedArea 𝔻 w p (Metric.ball 0 (1 - t)) := by
  have hw' := norm_lt_one_of_mem hw
  have hwpos : 0 < ‖w‖ := by linarith
  let ξ := w / (‖w‖ : ℂ)
  have hξ : ‖ξ‖ = 1 := by
    simp [ξ, hwpos.ne']
  have hwξ : w = (‖w‖ : ℂ) * ξ := by
    dsimp [ξ]
    field_simp [hwpos.ne']
  let v : ℂ := ((1 - 2 * t : ℝ) : ℂ) * ξ
  let B := Metric.ball v t
  have hv : ‖v‖ = 1 - 2 * t := by
    rw [show v = ((1 - 2 * t : ℝ) : ℂ) * ξ from rfl, norm_mul, hξ, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hvξ : ‖ξ - v‖ = 2 * t := by
    rw [show ξ - v = ((2 * t : ℝ) : ℂ) * ξ by push_cast [v]; ring]
    simp [hξ, abs_of_pos ht]
  have hblog : -Real.log ‖w‖ ≤ 2 * (1 - ‖w‖) := by
    have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hwpos)
    rw [Real.log_inv] at hh
    apply hh.trans
    rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hwpos]
    nlinarith [mul_nonneg (show 0 ≤ 1 - ‖w‖ by linarith)
      (show 0 ≤ 2 * ‖w‖ - 1 by linarith)]
  have hB (z : ℂ) (hz : z ∈ B) :
      ‖z‖ < 1 - t ∧ 1 - 3 * t < ‖z‖ ∧ ‖ξ - z‖ < 3 * t := by
    have hz' : ‖z - v‖ < t := by simpa [B, dist_eq_norm] using hz
    have hz'' : ‖v - z‖ < t := by simpa only [norm_sub_rev] using hz'
    refine ⟨?_, ?_, ?_⟩
    · linarith [norm_sub_norm_le z v]
    · linarith [norm_sub_norm_le v z]
    · linarith [norm_sub_le_norm_sub_add_norm_sub ξ v z]
  rw [greenWeightedArea_apply unitDisk w p _ (show IsOpen unitDisk from isOpen_ball)]
  have hsub : B ⊆ Metric.ball (0 : ℂ) (1 - t) ∩ (𝔻 \ {w}) := by
    intro z hz
    have hz' := (hB z hz).1
    exact ⟨mem_ball_zero_iff.mpr hz', mem_unit_of_norm (by linarith),
      fun h => by have e : z = w := mem_singleton_iff.mp h; rw [e] at hz'; linarith⟩
  have hconstant :
      ENNReal.ofReal (((-Real.log ‖w‖ / (64 * t)) ^ p) * (1 / (3 * t)) ^ 2) *
          planeArea B ≤
        ∫⁻ z in B, ENNReal.ofReal (Real.rpow (green 𝔻 w z).toReal p *
          hyperbolicDensity 𝔻 z ^ 2) ∂planeArea := by
    rw [← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    obtain ⟨hz₁, hz₂, hz₃⟩ := hB z hz
    have hzu : z ∈ 𝔻 := (hsub hz).2.1
    have hzneq : z ≠ w := fun e => (hsub hz).2.2 (mem_singleton_iff.mpr e)
    have hden : ‖1 - star w * z‖ ≤ 4 * t := by
      have hprod : star w * ξ = (‖w‖ : ℂ) := by
        have he : star ξ * ξ = 1 := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hξ]
          norm_num
        calc
          star w * ξ = star ((‖w‖ : ℂ) * ξ) * ξ := congrArg (fun z => star z * ξ) hwξ
          _ = (‖w‖ : ℂ) := by rw [star_mul, mul_comm (star ξ), mul_assoc, he, mul_one]; simp
      have hsplit : 1 - star w * z = (1 - (‖w‖ : ℂ)) + star w * (ξ - z) := by
        rw [mul_sub, hprod]
        ring
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_star, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have hh := mul_le_of_le_one_left (norm_nonneg (ξ - z)) hw'.le
      linarith
    have hφ := phi_norm_identity hw hzu
    have hφlt : ‖DiskPhi w z‖ < 1 :=
      norm_lt_one_of_mem ((DiskAutomorphisms.phi_biholomorphicPair w hw).2.2.1 hzu)
    have hφpos : 0 < ‖DiskPhi w z‖ := by
      rw [DiskPhi, norm_div]
      exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzneq))
        (norm_pos_iff.mpr (DiskAutomorphisms.denominator_ne_zero w hw z hzu))
    have hd₁ : 1 - ‖w‖ ≤ 1 - ‖w‖ ^ 2 := by
      nlinarith [mul_nonneg (norm_nonneg w) (show 0 ≤ 1 - ‖w‖ by linarith)]
    have hd₂ : t ≤ 1 - ‖z‖ ^ 2 := by
      nlinarith [mul_nonneg (norm_nonneg z) (show 0 ≤ 1 - ‖z‖ by linarith)]
    have hprod := mul_le_mul hd₁ hd₂ ht.le (show 0 ≤ 1 - ‖w‖ ^ 2 by linarith)
    have hden' : ‖1 - star w * z‖ ^ 2 ≤ (4 * t) ^ 2 := by
      gcongr
    have hd₃ := mul_le_mul_of_nonneg_left hden'
      (show 0 ≤ 1 - ‖DiskPhi w z‖ ^ 2 by
        nlinarith [mul_nonneg (norm_nonneg (DiskPhi w z)) (show 0 ≤ 1 - ‖DiskPhi w z‖ by linarith)])
    have hscaled : -Real.log ‖w‖ / (64 * t) ≤ (1 - ‖DiskPhi w z‖ ^ 2) / 2 := by
      rw [div_le_iff₀ (by positivity : 0 < 64 * t)]
      apply le_of_mul_le_mul_right ?_ ht
      calc
        -Real.log ‖w‖ * t ≤ 2 * ((1 - ‖w‖) * t) := by nlinarith [mul_le_mul_of_nonneg_right hblog ht.le]
        _ ≤ 2 * ((1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2)) := by linarith
        _ ≤ ((1 - ‖DiskPhi w z‖ ^ 2) / 2 * (64 * t)) * t := by
          rw [← hφ]
          nlinarith only [hd₃]
    have hgreen : -Real.log ‖w‖ / (64 * t) ≤ (green 𝔻 w z).toReal := by
      change _ ≤ Specs.YeChenExp.Green.planeGreen 𝔻 w z
      rw [planeGreen_unitDisk hw hzu]
      exact hscaled.trans (log_norm_lower hφpos)
    have hρ : 1 / (3 * t) ≤ hyperbolicDensity 𝔻 z := by
      rw [density_disk hzu]
      have hpos : 0 < 1 - ‖z‖ ^ 2 := ht.trans_le hd₂
      apply (div_le_div_iff₀ (by positivity) hpos).mpr
      nlinarith [sq_nonneg (1 - ‖z‖)]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul (Real.rpow_le_rpow
      (div_nonneg (neg_nonneg.mpr (Real.log_nonpos hwpos.le hw'.le)) (by positivity)) hgreen hp.le)
      (by gcongr) (sq_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  refine le_trans ?_ (hconstant.trans (lintegral_mono_set hsub))
  change _ ≤ _ * volume (Metric.ball v t)
  rw [Complex.volume_ball, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_pow ht.le, ← ENNReal.ofReal_mul (sq_nonneg t),
    ← ENNReal.ofReal_mul' (mul_nonneg (sq_nonneg t) Real.pi_pos.le)]
  apply ENNReal.ofReal_le_ofReal
  rw [show -Real.log ‖w‖ / (64 * t) = (1 / 64 : ℝ) * (-Real.log ‖w‖ / t) by ring,
    Real.mul_rpow (by norm_num) (div_nonneg (neg_nonneg.mpr (Real.log_nonpos hwpos.le hw'.le)) ht.le)]
  apply le_of_eq
  field_simp [ht.ne']
  ring

private theorem disk_image_height_lower {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    {F : ℂ → ℂ} (hF : HolomorphicOn unitDisk F) (hm : MapsTo F unitDisk unitDisk)
    {z : ℂ} (hz : ‖z‖ < r) (hFz : ‖F z‖ < r) (hne : F 0 ≠ 0) :
    (1 - r ^ 2) * (1 - r) ^ 2 / 2 ≤ -Real.log ‖F 0‖ := by
  have hzD := mem_unit_of_norm (hz.trans hr₁)
  have h0D : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hp := SchwarzPick.value_le F hF hm z hzD 0 h0D
  have hphi : ‖DiskPhi (F z) (F 0)‖ ≤ r := by
    exact hp.trans (by simpa [DiskPhi] using hz.le)
  have hb : 1 - r ≤ ‖1 - star (F z) * F 0‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (star (F z) * F 0)
    rw [norm_one, norm_mul, norm_star] at h
    have hmul := mul_le_of_le_one_right (norm_nonneg (F z)) (norm_lt_one_of_mem (hm h0D)).le
    linarith
  have hbs : (1 - r) ^ 2 ≤ ‖1 - star (F z) * F 0‖ ^ 2 := by
    gcongr
  have hh : 0 ≤ 1 - r ^ 2 := by
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hr₁.le)]
  have hrφ : 1 - r ^ 2 ≤ 1 - ‖DiskPhi (F z) (F 0)‖ ^ 2 := by
    have h : ‖DiskPhi (F z) (F 0)‖ ^ 2 ≤ r ^ 2 := by gcongr
    linarith
  have hlow := mul_le_mul hrφ hbs (sq_nonneg (1 - r)) (hh.trans hrφ)
  rw [phi_norm_identity (hm hzD) (hm h0D)] at hlow
  have hna := norm_lt_one_of_mem (hm h0D)
  have hhigh : (1 - ‖F z‖ ^ 2) * (1 - ‖F 0‖ ^ 2) ≤ 1 - ‖F 0‖ ^ 2 :=
    mul_le_of_le_one_left (by nlinarith [mul_nonneg (norm_nonneg (F 0)) (sub_nonneg.mpr hna.le)])
      (by nlinarith [sq_nonneg ‖F z‖])
  exact (div_le_div_of_nonneg_right (hlow.trans hhigh) (by norm_num)).trans
    (log_norm_lower (norm_pos_iff.mpr hne))

private theorem weightedArea_chart_ball {U : Set ℂ} {ψ φ : ℂ → ℂ}
    (h : BiholomorphicPair unitDisk U ψ φ) (hs : IsSimplyConnected U) (hpr : U ≠ univ)
    {y : ℂ} (hy : y ∈ U) (p r : ℝ) :
    greenWeightedArea U y p (U ∩ φ ⁻¹' ball 0 r) =
      greenWeightedArea unitDisk (φ y) p (ball 0 r) := by
  have hcont : ContinuousOn ψ unitDisk := fun z hz =>
    (h.1.2 z hz).continuousAt.continuousWithinAt
  have hcontφ : ContinuousOn φ U := fun z hz =>
    (h.2.1.2 z hz).continuousAt.continuousWithinAt
  have ho : IsOpen unitDisk := isOpen_ball
  have hmap := greenWeightedArea_map (F := ψ) p ho (ball_simplyConnected 0 zero_lt_one)
    (ball_proper 0 1) h.2.1.1 hs hpr (h.2.2.2.1 hy) ⟨φ, h⟩
  rw [h.2.2.2.2.2 hy] at hmap
  change Measure.map ψ (greenWeightedArea unitDisk (φ y) p) = greenWeightedArea U y p at hmap
  rw [← hmap, Measure.map_apply_of_aemeasurable (weightedArea_aemeasurable ho hcont _ _)
    (hcontφ.isOpen_inter_preimage h.2.1.1 isOpen_ball).measurableSet,
    greenWeightedArea_apply unitDisk _ _ _ ho, greenWeightedArea_apply unitDisk _ _ _ ho]
  have he : ψ ⁻¹' (U ∩ φ ⁻¹' ball 0 r) ∩ (unitDisk \ {φ y}) =
      ball 0 r ∩ (unitDisk \ {φ y}) := by
    ext z
    constructor
    · rintro ⟨hz, hzD, hneq⟩
      refine ⟨?_, hzD, hneq⟩
      simpa only [mem_preimage, h.2.2.2.2.1 hzD] using hz.2
    · rintro ⟨hz, hzD, hneq⟩
      exact ⟨⟨h.2.2.1 hzD, by simpa only [mem_preimage, h.2.2.2.2.1 hzD] using hz⟩, hzD, hneq⟩
  rw [he]

private theorem clipped_sum_bound {I J : Finset ℕ} (hJI : J ⊆ I)
    {p L : ℝ} (hL : 0 < L)
    {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    (large : ℕ → Prop) [DecidablePred large]
    (hone : (I.filter large).card ≤ 1)
    {σ : ℕ → ℝ≥0∞} {mass : ℝ≥0∞} (hmass : mass < ⊤)
    (htel : (∑ i ∈ I, σ i) ≤ mass + ENNReal.ofReal (L * ∑ i ∈ J, min (u i ^ p) 1))
    (hlow : ∀ i ∈ I, ¬large i → ENNReal.ofReal (2 * L * min (u i ^ p) 1) ≤ σ i) :
    (∑ i ∈ I, min (u i ^ p) 1) ≤ 2 + mass.toReal / L := by
  let v (i : ℕ) : ℝ := min (u i ^ p) 1
  have hv (i : ℕ) : 0 ≤ v i := le_min (Real.rpow_nonneg (hu i) _) zero_le_one
  let smallSum := ∑ i ∈ I.filter (fun i => ¬large i), v i
  have hsplit : (∑ i ∈ I, v i) ≤ smallSum + 1 := by
    have hlarge : (∑ i ∈ I.filter large, v i) ≤ 1 := by
      calc
        _ ≤ ∑ i ∈ I.filter large, (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => min_le_right _ _)
        _ ≤ 1 := by simpa using (Nat.cast_le (α := ℝ)).mpr hone
    have he := Finset.sum_filter_add_sum_filter_not I large v
    linarith
  have hJ : (∑ i ∈ J, v i) ≤ smallSum + 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hJI (fun i _ _ => hv i)).trans hsplit
  have hμ : ENNReal.ofReal (2 * L * smallSum) ≤ ∑ i ∈ I, σ i := by
    rw [show 2 * L * smallSum = ∑ i ∈ I.filter (fun i => ¬large i), 2 * L * v i
      from Finset.mul_sum .., ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (by positivity) (hv i))]
    exact (Finset.sum_le_sum (fun i hi => hlow i (Finset.mem_filter.mp hi).1
      (Finset.mem_filter.mp hi).2)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => zero_le))
  have hfin := (hμ.trans htel).trans (add_le_add_right
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hJ hL.le)) _)
  have hs : 0 ≤ smallSum := Finset.sum_nonneg (fun i _ => hv i)
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hmass.ne, ENNReal.ofReal_ne_top⟩) hfin
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add hmass.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at hreal
  have hs' : smallSum ≤ 1 + mass.toReal / L := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hL]
    nlinarith
  exact hsplit.trans (by linarith)

private theorem powers_of_clipped_bound {I : Finset ℕ} (hI : I.Nonempty) {u : ℕ → ℝ} {p C : ℝ}
    (hp : 0 < p) (hp₂ : p < 2) (hu : ∀ i, 0 ≤ u i)
    (h : (∑ i ∈ I, min (u i ^ p) 1) ≤ C) :
    (∀ M : ℝ, (∀ i ∈ I, u i ≤ M) →
      (∑ i ∈ I, u i ^ p) ≤ C * max 1 (M ^ p)) ∧
    (∀ δ : ℝ, δ ≤ 1 → (∀ i ∈ I, u i ≤ δ) →
      (∑ i ∈ I, u i ^ 2) ≤ C * δ ^ (2 - p)) := by
  constructor
  · intro M hM
    calc
      _ ≤ ∑ i ∈ I, min (u i ^ p) 1 * max 1 (M ^ p) := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases hsmall : u i ^ p ≤ 1
        · rw [min_eq_left hsmall]
          exact le_mul_of_one_le_right (Real.rpow_nonneg (hu i) _) (le_max_left _ _)
        · rw [min_eq_right (le_of_not_ge hsmall), one_mul]
          exact (Real.rpow_le_rpow (hu i) (hM i hi) hp.le).trans (le_max_right _ _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right h (zero_le_one.trans (le_max_left _ _))
  · intro δ hd hδ
    calc
      _ ≤ ∑ i ∈ I, min (u i ^ p) 1 * δ ^ (2 - p) := by
        apply Finset.sum_le_sum
        intro i hi
        have hu₁ := (hδ i hi).trans hd
        have hv₁ := (Real.rpow_le_rpow (hu i) hu₁ hp.le).trans_eq (Real.one_rpow p)
        have he : u i ^ 2 = u i ^ p * u i ^ (2 - p) := by
          rw [← Real.rpow_add' (hu i) (by linarith : p + (2 - p) ≠ 0),
            show p + (2 - p) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        rw [min_eq_left hv₁, he]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hu i) (hδ i hi)
          (by linarith : 0 ≤ 2 - p)) (Real.rpow_nonneg (hu i) _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        obtain ⟨i, hi⟩ := hI
        exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg ((hu i).trans (hδ i hi)) _)

theorem separated_returns : Specs.YeChenExp.CWeighted.separated_returns_type := by
  classical
  intro p hp hp₂
  obtain ⟨L, hL, htel⟩ := greenWeightedArea_sum_le p hp hp₂
  let K := Real.pi / 9 * (1 / 64 : ℝ) ^ p
  have hK : 0 < K := mul_pos (div_pos Real.pi_pos (by norm_num))
    (Real.rpow_pos_of_pos (by norm_num) _)
  let t := min (1 / 4) (K / (2 * L))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hK (by positivity))
  have htq : t ≤ 1 / 4 := min_le_left ..
  have htp : 2 * L * t ^ p ≤ K := by
    have ht' : t ≤ K / (2 * L) := min_le_right ..
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one ht.le (by linarith) hp.le)
      (by positivity)).trans (by
        rw [mul_comm]
        exact (le_div_iff₀ (by positivity)).mp ht')
  let r := 1 - t
  have hr : 0 < r := by dsimp [r]; linarith
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have hr₂ : 0 < 1 - r ^ 2 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr₁.le)]
  let ε := (1 - r ^ 2) * (1 - r) ^ 2 / 4
  have hε : 0 < ε := by unfold ε; positivity
  let C := 2 + (greenWeightedMass p).toReal / L
  have hC : 0 < C := by unfold C; positivity
  refine ⟨ε, C, hε, hC, ?_⟩
  intro c Γ x q m a b hΓ hadm hab hbq hne hsep
  let I := Finset.Icc a b
  let U := lagPiece c Γ x q m
  let y := lagPoint c x q
  let u (i : ℕ) := (lagHeight c Γ x q m i).toReal
  have hu (i : ℕ) : 0 ≤ u i := ENNReal.toReal_nonneg
  have hq (i : ℕ) (hi : i ∈ I) : i ≤ q :=
    (Finset.mem_Icc.mp hi).2.trans hbq
  have hdom (i : ℕ) (hi : i ∈ I) : IsOpen (U i) ∧ IsSimplyConnected (U i) ∧ U i ≠ univ := by
    obtain ⟨hD, hs, hp⟩ := puzzlePiece_domain hΓ (hadm i (hq i hi))
    exact ⟨hD.2.1, hs, hp⟩
  have hy_mem (i : ℕ) (hi : i ∈ I) : y i ∈ U i :=
    mem_connectedComponentIn (hadm i (hq i hi))
  let ψ (i : ℕ) := (normalizedRiemannPair (U i) 0).1
  let φ (i : ℕ) := (normalizedRiemannPair (U i) 0).2
  have hchart (i : ℕ) (hi : i ∈ I) (h0 : 0 ∈ U i) :
      BiholomorphicPair unitDisk (U i) (ψ i) (φ i) ∧ ψ i 0 = 0 := by
    obtain ⟨ho, hs, hp⟩ := hdom i hi
    obtain ⟨_, hpair, hzero, _⟩ :=
      normalized_riemann_pair (isRiemannComponent_of_domain ho hs hp h0)
    have hcc := hs.isPathConnected.isConnected.2.connectedComponentIn h0
    change BiholomorphicPair unitDisk (connectedComponentIn (U i) 0) (ψ i) (φ i) at hpair
    rw [hcc] at hpair
    exact ⟨hpair, hzero⟩
  have hheight (i : ℕ) (hi : i ∈ I) (h0 : 0 ∈ U i) {z : ℂ} (hz : z ∈ U i)
      (hz0 : z ≠ 0) : (green (U i) 0 z).toReal = -Real.log ‖φ i z‖ := by
    obtain ⟨ho, hs, hp⟩ := hdom i hi
    obtain ⟨hpair, hzero⟩ := hchart i hi h0
    have hcc := hs.isPathConnected.isConnected.2.connectedComponentIn h0
    exact planeGreen_eq_riemann (isRiemannComponent_of_domain ho hs hp h0)
      (hcc.symm ▸ hpair) hzero (hcc.symm ▸ hz) hz0
  -- In a chart fixing zero, this is the Green superlevel set at height -log r.
  let E (i : ℕ) := if 0 ∈ U i then U i ∩ φ i ⁻¹' ball 0 r else ∅
  have hE (i : ℕ) (hi : i ∈ I) : MeasurableSet (E i) ∧ E i ⊆ U i := by
    by_cases h0 : 0 ∈ U i
    · rw [show E i = U i ∩ φ i ⁻¹' ball 0 r from ite_eq_left h0]
      have h : ContinuousOn (φ i) (U i) := fun z hz =>
        ((hchart i hi h0).1.2.1.2 z hz).continuousAt.continuousWithinAt
      exact ⟨(h.isOpen_inter_preimage (hdom i hi).1 isOpen_ball).measurableSet, inter_subset_left⟩
    · simp [E, h0]
  have hdisj (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) (hij : i < j) :
      Disjoint ((f c)^[j - i] '' E j) (E i) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hFz
    have h0j : (0 : ℂ) ∈ U j := by by_contra h; simp [E, h] at hz
    have h0i : (0 : ℂ) ∈ U i := by by_contra h; simp [E, h] at hFz
    obtain ⟨hjpair, hjzero⟩ := hchart j hj h0j
    obtain ⟨hipair, hizero⟩ := hchart i hi h0i
    rw [show E j = U j ∩ φ j ⁻¹' ball 0 r from ite_eq_left h0j] at hz
    rw [show E i = U i ∩ φ i ⁻¹' ball 0 r from ite_eq_left h0i] at hFz
    let g := (f c)^[j - i]
    have hd : m + i + (j - i) = m + j := by omega
    have hmaps₀ := puzzlePiece_mapsTo (n := m + i) (k := j - i) (z := y j)
      (by rw [hd]; exact hadm j (hq j hj))
    rw [hd, iterate_lagPoint c x hij.le (hq j hj)] at hmaps₀
    have hmaps : MapsTo g (U j) (U i) := hmaps₀
    let F := φ i ∘ g ∘ ψ j
    have hf : Differentiable ℂ (f c) := fun w => (hasDerivAt_f c w).differentiableAt
    have hFg : Differentiable ℂ g := hf.iterate _
    have hF : HolomorphicOn unitDisk F := by
      refine ⟨isOpen_ball, fun w hw => ?_⟩
      have hcomp : DifferentiableAt ℂ (g ∘ ψ j) w :=
        (hFg (ψ j w)).comp w (hjpair.1.2 w hw)
      exact (hipair.2.1.2 _ (hmaps (hjpair.2.2.1 hw))).comp w hcomp
    have hmF : MapsTo F unitDisk unitDisk :=
      hipair.2.2.2.1.comp (hmaps.comp hjpair.2.2.1)
    have hFn : F 0 ≠ 0 := by
      intro he
      have hmem := hmaps h0j
      change φ i (g (ψ j 0)) = 0 at he
      rw [hjzero] at he
      have h := hipair.2.2.2.2.2 hmem
      rw [he, hizero] at h
      exact iterate_exponential_ne_zero hΓ.1 (Nat.sub_pos_of_lt hij) 0 h.symm
    have hinput : ‖φ j z‖ < r := mem_ball_zero_iff.mp hz.2
    have houtput : ‖F (φ j z)‖ < r := by
      change ‖φ i (g (ψ j (φ j z)))‖ < r
      rw [hjpair.2.2.2.2.2 hz.1]
      exact mem_ball_zero_iff.mp hFz.2
    have hlow := disk_image_height_lower hr.le hr₁ hF hmF hinput houtput hFn
    have hu₀ := hheight i hi h0i (hmaps h0j)
      (iterate_exponential_ne_zero hΓ.1 (Nat.sub_pos_of_lt hij) 0)
    have hsep₀ := hsep i hi j hj hij ⟨hq i hi, h0i⟩ ⟨hq j hj, h0j⟩
    change (green (U i) 0 (g 0)).toReal ≤ ε at hsep₀
    rw [hu₀] at hsep₀
    change (1 - r ^ 2) * (1 - r) ^ 2 / 2 ≤ -Real.log ‖φ i (g (ψ j 0))‖ at hlow
    rw [hjzero] at hlow
    have hε' : ε < (1 - r ^ 2) * (1 - r) ^ 2 / 2 := calc
      ε < 2 * ε := by linarith
      _ = _ := by dsimp [ε]; ring
    exact (not_le_of_gt hε') (hlow.trans hsep₀)
  have hlarge : (I.filter (fun i => y i ∈ E i)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi, hei⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj, hej⟩ := Finset.mem_filter.mp hj
    have hcontra {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I)
        (hei : y i ∈ E i) (hej : y j ∈ E j) (hij : i < j) : False := by
      exact Set.disjoint_left.mp (hdisj i hi j hj hij)
        ⟨y j, hej, iterate_lagPoint c x hij.le (hq j hj)⟩ hei
    exact le_antisymm (le_of_not_gt (hcontra hj hi hej hei))
      (le_of_not_gt (hcontra hi hj hei hej))
  have hσ (i : ℕ) (hi : i ∈ I) (hsmall : y i ∉ E i) :
      ENNReal.ofReal (2 * L * min (u i ^ p) 1) ≤ greenWeightedArea (U i) (y i) p (E i) := by
    by_cases h0 : 0 ∈ U i
    · obtain ⟨hpair, _⟩ := hchart i hi h0
      rw [show E i = U i ∩ φ i ⁻¹' ball 0 r from ite_eq_left h0] at hsmall ⊢
      rw [weightedArea_chart_ball hpair (hdom i hi).2.1 (hdom i hi).2.2 (hy_mem i hi)]
      have hw := hpair.2.2.2.1 (hy_mem i hi)
      have hd : 1 - ‖φ i (y i)‖ ≤ t := by
        have hn : ¬‖φ i (y i)‖ < r :=
          fun hn => hsmall ⟨hy_mem i hi, mem_ball_zero_iff.mpr hn⟩
        dsimp [r] at hn
        linarith [le_of_not_gt hn]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (disk_weighted_lower (lt_trans zero_lt_one hp) ht htq hw hd)
      have he : u i = -Real.log ‖φ i (y i)‖ := hheight i hi h0 (hy_mem i hi) (hne i hi)
      rw [← he, Real.div_rpow (hu i) ht.le]
      refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans ?_
      calc
        2 * L * u i ^ p = (2 * L * t ^ p) * (u i ^ p / t ^ p) := by
          field_simp [(Real.rpow_pos_of_pos ht p).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right htp (div_nonneg (Real.rpow_nonneg (hu i) _) (by positivity))
    · have hu₀ : u i = 0 := by
        change (lagHeight c Γ x q m i).toReal = 0
        rw [lagHeight_of_zero_not_mem c Γ x q m i h0, ENNReal.toReal_zero]
      simp [hu₀, Real.zero_rpow (by linarith : p ≠ 0)]
  have hbound := clipped_sum_bound (I := I) (J := Finset.Ico a b)
    (fun _ hi => Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2.le⟩)
    hL hu (fun i => y i ∈ E i) hlarge ((greenWeightedMass_lt_top p).mpr hp)
    (htel hΓ hadm hab hbq E hE hdisj) hσ
  exact ⟨hbound, powers_of_clipped_bound ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
    (lt_trans zero_lt_one hp) hp₂ hu hbound⟩

end YeChenExp
