import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtSampling
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology

noncomputable section

namespace YeChenII

abbrev timeOrbit : RtSamplingSpec.timeOrbitType := RtSamplingSpec.timeOrbit
abbrev timeSegmentMargin : RtSamplingSpec.timeSegmentMarginType := RtSamplingSpec.timeSegmentMargin

private lemma timeOrbit_succ (η : ℝ) (pert : ℂ → ℂ) (j : ℕ) (w : ℂ) :
    timeOrbit η pert (j + 1) w =
      timeOrbit η pert j w + (η : ℂ) + pert (timeOrbit η pert j w) :=
  Function.iterate_succ_apply' _ _ _

private lemma timeOrbit_error (η : ℝ) (pert : ℂ → ℂ) (w : ℂ) (j : ℕ) :
    ‖timeOrbit η pert j w - w - (((j : ℝ) * η : ℝ) : ℂ)‖ ≤
      ∑ k ∈ Finset.range j, ‖pert (timeOrbit η pert k w)‖ := by
  induction j with
  | zero => simp [timeOrbit, RtSamplingSpec.timeOrbit]
  | succ j ih =>
    rw [Finset.sum_range_succ, timeOrbit_succ]
    push_cast
    convert (norm_add_le
      (timeOrbit η pert j w - w - (j : ℂ) * (η : ℂ))
      (pert (timeOrbit η pert j w))).trans (add_le_add_left (by push_cast at ih; exact ih) _) using 2
    ring

private lemma timeOrbit_re (η : ℝ) (pert : ℂ → ℂ) (R : Set ℂ) (w : ℂ) (n : ℕ)
    (hstep : ∀ z ∈ R, η / 2 ≤ ((η : ℂ) + pert z).re)
    (hmem : ∀ j < n, timeOrbit η pert j w ∈ R) :
    ∀ i j, i ≤ j → j ≤ n →
      (timeOrbit η pert i w).re + ((j : ℝ) - i) * (η / 2) ≤
        (timeOrbit η pert j w).re := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    intro hj
    have h := hstep _ (hmem j (by omega))
    have h₁ := ih (by omega)
    rw [timeOrbit_succ]
    simp only [Complex.add_re, Complex.ofReal_re] at h ⊢
    push_cast
    linarith

private lemma diskMultiplicity {x : ℕ → ℂ} {n : ℕ} {η r : ℝ} (hη : 0 < η)
    (hr : 0 < r) (hsep : ∀ i j, i ≤ j → j < n →
      (x i).re + ((j : ℝ) - i) * (η / 2) ≤ (x j).re)
    (z : ℂ) :
    (by classical exact (((Finset.range n).filter fun j => z ∈ ball (x j) r).card : ℝ)) ≤
      1 + 4 * r / η := by
  classical
  let s := (Finset.range n).filter fun j => z ∈ ball (x j) r
  change (s.card : ℝ) ≤ _
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    let b := s.max' hs
    have ha := Finset.min'_mem s hs
    have hb := Finset.max'_mem s hs
    have hab : a ≤ b := Finset.min'_le s b hb
    have hsub : s ⊆ Finset.Icc a b :=
      fun j hj => Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hj, Finset.le_max' _ _ hj⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hn : b < n := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hx (j : ℕ) (hj : j ∈ s) : |z.re - (x j).re| < r := by
      have hball := Finset.mem_filter.mp hj |>.2
      rw [mem_ball, dist_eq_norm] at hball
      simpa only [Complex.sub_re, Real.norm_eq_abs] using
        (Complex.abs_re_le_norm (z - x j)).trans_lt hball
    have h := hsep a b hab hn
    have hba : b + 1 - a + a = b + 1 := Nat.sub_add_cancel (by omega)
    have hc := (show (s.card : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) by exact_mod_cast hcard)
    have hd := (show ((b + 1 - a : ℕ) : ℝ) + (a : ℝ) = (b : ℝ) + 1 by exact_mod_cast hba)
    have hlo := (abs_lt.mp (hx b hb)).1
    have hhi := (abs_lt.mp (hx a ha)).2
    rw [show 1 + 4 * r / η = (η + 4 * r) / η by field_simp]
    apply (le_div_iff₀ hη).mpr
    nlinarith [mul_le_mul_of_nonneg_right (show (s.card : ℝ) ≤ (b : ℝ) + 1 - a by linarith) hη.le]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs, show 0 ≤ 1 + 4 * r / η by positivity]


private lemma polar_lintegral (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, g z) =
      ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal ρ * g (circleMap 0 ρ θ) := by
  rw [← Complex.lintegral_comp_polarCoord_symm, show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl]
  change (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    ENNReal.ofReal p.1 * g (Complex.polarCoord.symm p)
      ∂(volume : Measure ℝ).prod (volume : Measure ℝ)) = _
  rw [setLIntegral_prod]
  · congr 1
    funext ρ
    congr 1
    funext θ
    simp [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I]
  · have hm : Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
      simp only [Complex.polarCoord_symm_apply]
      fun_prop
    exact (measurable_fst.ennreal_ofReal.mul (hg.comp hm)).aemeasurable

private lemma circle_submean_lintegral {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ∀ z ∈ closedBall (0 : ℂ) ρ, DifferentiableAt ℂ f z) :
    (∫⁻ _ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal ‖f 0‖) ≤
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal ‖f (circleMap 0 ρ θ)‖ := by
  have hc : ContinuousOn f (closedBall (0 : ℂ) ρ) :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hval : Real.circleAverage f 0 ρ = f 0 := by
    apply circleAverage_of_differentiable_on_off_countable Set.countable_empty
    · rwa [abs_of_pos hρ]
    · intro z hz
      rw [abs_of_pos hρ] at hz
      exact hf z (ball_subset_closedBall hz.1)
  have hle := Real.norm_circleAverage_le_circleAverage_norm (f := f) (c := 0) (R := ρ)
  rw [hval, Real.circleAverage_eq_integral_add (-Real.pi),
    intervalIntegral.integral_comp_add_right (f := fun θ => ‖f (circleMap 0 ρ θ)‖)] at hle
  rw [show 0 + -Real.pi = -Real.pi by ring,
    show 2 * Real.pi + -Real.pi = Real.pi by ring,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo, smul_eq_mul] at hle
  have hcont : ContinuousOn (fun θ => ‖f (circleMap 0 ρ θ)‖)
      (Icc (-Real.pi) Real.pi) := by
    apply (hc.comp ((show Continuous (circleMap 0 ρ) by unfold circleMap; fun_prop)).continuousOn ?_).norm
    intro θ _
    have hm := circleMap_mem_sphere' (0 : ℂ) ρ θ
    rw [abs_of_pos hρ] at hm
    exact sphere_subset_closedBall hm
  have hi : IntegrableOn (fun θ => ‖f (circleMap 0 ρ θ)‖)
      (Ioo (-Real.pi) Real.pi) volume :=
    (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => norm_nonneg _),
    setLIntegral_const, Real.volume_Ioo]
  rw [← ENNReal.ofReal_mul (norm_nonneg _), show Real.pi - -Real.pi = 2 * Real.pi by ring]
  apply ENNReal.ofReal_le_ofReal
  rw [← le_div_iff₀ (by positivity : 0 < 2 * Real.pi)]
  simpa only [div_eq_inv_mul] using hle


private lemma ball_submean_at_zero {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ ball (0 : ℂ) r, DifferentiableAt ℂ f z) :
    ENNReal.ofReal (Real.pi * r ^ 2 * ‖f 0‖) ≤
      ∫⁻ z in ball (0 : ℂ) r, ENNReal.ofReal ‖f z‖ := by
  classical
  let B := ball (0 : ℂ) r
  let F : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal ‖f z‖
  let K : ℂ → ℝ≥0∞ := fun _ => ENNReal.ofReal ‖f 0‖
  have hF : Measurable (B.indicator F) := by
    have hc : ContinuousOn F B := fun z hz =>
      (ENNReal.continuous_ofReal.continuousAt.comp ((hf z hz).continuousAt.norm)).continuousWithinAt
    apply measurable_of_isOpen
    intro t ht
    obtain ⟨u, hu, he⟩ := continuousOn_iff'.mp hc t ht
    change MeasurableSet (B.piecewise F (fun _ => 0) ⁻¹' t)
    rw [piecewise_preimage, Set.ite, he]
    exact (hu.measurableSet.inter measurableSet_ball).union
      ((measurable_const ht.measurableSet).diff measurableSet_ball)
  have hK : Measurable (B.indicator K) := measurable_const.indicator measurableSet_ball
  have hconst : (∫⁻ z in B, K z) = ENNReal.ofReal (Real.pi * r ^ 2 * ‖f 0‖) := by
    simp only [K, setLIntegral_const, B, Complex.volume_ball]
    rw [ENNReal.ofReal_mul (show 0 ≤ Real.pi * r ^ 2 by positivity),
      ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hr.le]
    have hπ : ENNReal.ofReal Real.pi = (NNReal.pi : ℝ≥0∞) := by
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    rw [hπ]
    ac_rfl
  rw [← hconst, ← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
    polar_lintegral _ hK, polar_lintegral _ hF]
  apply setLIntegral_mono' measurableSet_Ioi
  intro ρ hρ
  have hp : 0 < ρ := hρ
  have hmem (θ : ℝ) : circleMap 0 ρ θ ∈ B ↔ ρ < r := by
    simp [B, mem_ball, dist_zero_right, abs_of_pos hp]
  by_cases hlt : ρ < r
  · have hf' : ∀ z ∈ closedBall (0 : ℂ) ρ, DifferentiableAt ℂ f z := by
      intro z hz
      exact hf z (closedBall_subset_ball hlt hz)
    simp only [indicator_of_mem ((hmem _).mpr hlt), F, K]
    rw [lintegral_const_mul _ measurable_const]
    have hmf : Measurable (fun θ => F (circleMap 0 ρ θ)) := by
      have hh : Measurable (fun θ => B.indicator F (circleMap 0 ρ θ)) :=
        hF.comp (by unfold circleMap; fun_prop)
      simpa only [indicator_of_mem ((hmem _).mpr hlt)] using hh
    rw [lintegral_const_mul _ hmf]
    exact mul_le_mul_right (circle_submean_lintegral hp hf') _
  · simp [indicator_of_notMem (fun h => hlt ((hmem _).mp h)), F, K]

private lemma ball_submean {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ ball c r, DifferentiableAt ℂ f z) :
    ENNReal.ofReal (Real.pi * r ^ 2 * ‖f c‖) ≤
      ∫⁻ z in ball c r, ENNReal.ofReal ‖f z‖ := by
  have h := ball_submean_at_zero (f := fun z => f (z + c)) hr (by
    intro z hz
    apply (hf (z + c) _).comp z (differentiableAt_id.add_const _)
    simpa [mem_ball, dist_eq_norm] using hz)
  simp only [zero_add] at h
  convert h using 1
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
    ← lintegral_add_right_eq_self (g := c)]
  congr 1
  funext z
  have hm : z + c ∈ ball c r ↔ z ∈ ball (0 : ℂ) r := by
    simp [mem_ball, dist_eq_norm]
  by_cases hz : z ∈ ball (0 : ℂ) r
  · simp [indicator_of_mem hz, indicator_of_mem (hm.mpr hz)]
  · simp [indicator_of_notMem hz, indicator_of_notMem (mt hm.mp hz)]


private lemma sum_disk_integrals {R : Set ℂ} {f : ℂ → ℂ}
    {centers : ℕ → ℂ} {n : ℕ} {r M : ℝ} (hR : IsOpen R)
    (hf : ContinuousOn f R)
    (hsub : ∀ j < n, ball (centers j) r ⊆ R)
    (hm : ∀ z : ℂ,
      (by classical exact (((Finset.range n).filter fun j => z ∈ ball (centers j) r).card : ℝ))
        ≤ M) :
    (∑ j ∈ Finset.range n, ∫⁻ z in ball (centers j) r, ENNReal.ofReal ‖f z‖) ≤
      ENNReal.ofReal M * ∫⁻ z in R, ENNReal.ofReal ‖f z‖ := by
  classical
  let g : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal ‖f z‖
  let D := fun j => ball (centers j) r
  have hg : AEMeasurable g (volume.restrict R) :=
    (ENNReal.continuous_ofReal.continuousOn.comp hf.norm (mapsTo_univ _ _)).aemeasurable hR.measurableSet
  have heq (j : ℕ) (hj : j ∈ Finset.range n) :
      (∫⁻ z in D j, g z) = ∫⁻ z in R, (D j).indicator g z := by
    rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
      Set.inter_eq_left.mpr (hsub j (Finset.mem_range.mp hj))]
  change (∑ j ∈ Finset.range n, ∫⁻ z in D j, g z) ≤ _
  rw [Finset.sum_congr rfl heq,
    ← lintegral_finsetSum' _ (fun j _ => hg.indicator measurableSet_ball),
    ← lintegral_const_mul'' _ hg]
  apply lintegral_mono
  intro z
  simp only [Set.indicator_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard := ENNReal.ofReal_le_ofReal (hm z)
  simp only [ENNReal.ofReal_natCast] at hcard
  exact mul_le_mul_left hcard _

private lemma sample_prefix {R : Set ℂ} {f : ℂ → ℂ} {x : ℕ → ℂ} {n : ℕ}
    {η τ A r : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hr : 0 < r)
    (hτ : 0 ≤ τ) (hA : 0 ≤ A)
    (hf : DiskSpec.HolomorphicOn R f)
    (harea : (∫⁻ z in R, ENNReal.ofReal ‖f z‖) ≤ ENNReal.ofReal (A * η ^ 3 * τ))
    (hsub : ∀ j < n, ball (x j) r ⊆ R)
    (hsep : ∀ i j, i ≤ j → j < n →
      (x i).re + ((j : ℝ) - i) * (η / 2) ≤ (x j).re) :
    (∑ j ∈ Finset.range n, ‖f (x j)‖) ≤
      ((1 + 4 * r) * A / (Real.pi * r ^ 2)) * η ^ 2 * τ := by
  classical
  have hv : 0 < Real.pi * r ^ 2 := by positivity
  have hM : 0 ≤ 1 + 4 * r / η := by positivity
  have hcontinuous : ContinuousOn f R := fun z hz => (hf.2 z hz).continuousAt.continuousWithinAt
  have hsum : ENNReal.ofReal ((Real.pi * r ^ 2) *
      (∑ j ∈ Finset.range n, ‖f (x j)‖)) ≤
        ENNReal.ofReal (1 + 4 * r / η) * ENNReal.ofReal (A * η ^ 3 * τ) := by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    calc
      _ ≤ ∑ j ∈ Finset.range n, ∫⁻ z in ball (x j) r, ENNReal.ofReal ‖f z‖ :=
        Finset.sum_le_sum fun j hj =>
          ball_submean hr (fun z hz => hf.2 z (hsub j (Finset.mem_range.mp hj) hz))
      _ ≤ ENNReal.ofReal (1 + 4 * r / η) * ∫⁻ z in R, ENNReal.ofReal ‖f z‖ :=
        sum_disk_integrals hf.1 hcontinuous hsub (diskMultiplicity hη hr hsep)
      _ ≤ _ := mul_le_mul_right harea _
  rw [← ENNReal.ofReal_mul hM, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hsum
  calc
    _ ≤ ((1 + 4 * r / η) * (A * η ^ 3 * τ)) / (Real.pi * r ^ 2) :=
      (le_div_iff₀ hv).mpr (by simpa [mul_comm] using hsum)
    _ = ((η + 4 * r) * A / (Real.pi * r ^ 2)) * η ^ 2 * τ := by field_simp
    _ ≤ _ := by gcongr


private lemma orbit_with_margin {R : Set ℂ} {f : ℂ → ℂ}
    {η τ A δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ)
    (hA : 0 ≤ A) (hf : DiskSpec.HolomorphicOn R f)
    (hstep : ∀ z ∈ R, η / 2 ≤ ((η : ℂ) + f z).re)
    (harea : (∫⁻ z in R, ENNReal.ofReal ‖f z‖) ≤ ENNReal.ofReal (A * η ^ 3 * τ))
    {m : ℕ} {w : ℂ} (hmargin : timeSegmentMargin R δ η m w) :
    let r := δ / 8
    let C := (1 + 4 * r) * A / (Real.pi * r ^ 2)
    C * η ^ 2 * τ < δ / 2 →
      ∀ j ≤ m, timeOrbit η f j w ∈ R ∧
        ‖timeOrbit η f j w - w - (((j : ℝ) * η : ℝ) : ℂ)‖ ≤ C * η ^ 2 * τ ∧
        (∑ k ∈ Finset.range j, ‖f (timeOrbit η f k w)‖) ≤ C * η ^ 2 * τ := by
  dsimp only
  let r := δ / 8
  let C := (1 + 4 * r) * A / (Real.pi * r ^ 2)
  change C * η ^ 2 * τ < δ / 2 → _
  intro hsmall j
  let x := fun j => timeOrbit η f j w
  let ideal := fun j : ℕ => w + (((j : ℝ) * η : ℝ) : ℂ)
  have hideal (j : ℕ) (hj : j ≤ m) : ball (ideal j) δ ⊆ R :=
    hmargin _ ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hη.le⟩
  have hdist (j : ℕ) : dist (x j) (ideal j) = ‖x j - w - (((j : ℝ) * η : ℝ) : ℂ)‖ := by
    simp [ideal, dist_eq_norm, sub_sub]
  induction j using Nat.strong_induction_on
  rename_i j ih
  intro hj
  have hdisks (k : ℕ) (hk : k < j) : ball (x k) r ⊆ R := by
    have hk' : k ≤ m := by omega
    have he := (ih k hk hk').2.1
    have hd : dist (x k) (ideal k) < δ / 2 := (le_of_eq (hdist k)).trans_lt (he.trans_lt hsmall)
    intro z hz
    apply hideal k hk'
    rw [mem_ball] at hz ⊢
    have ht := dist_triangle z (x k) (ideal k)
    dsimp [r] at hz
    linarith
  have hsep : ∀ i k, i ≤ k → k < j →
      (x i).re + ((k : ℝ) - i) * (η / 2) ≤ (x k).re :=
    fun i k hik hk =>
      timeOrbit_re η f R w j hstep (fun l hl => (ih l hl (by omega)).1) i k hik hk.le
  have hs := sample_prefix hη hη1 (show 0 < r by positivity) hτ hA hf harea hdisks hsep
  have he := (timeOrbit_error η f w j).trans hs
  refine ⟨hideal j hj ?_, he, hs⟩
  rw [mem_ball, hdist]
  linarith

theorem timeSampling : RtSamplingSpec.TimeSampling := by
  intro ι l R η τ f δ hδ hη hτ hreg hmass
  obtain ⟨A, hA, hmass⟩ := hmass
  let r := δ / 8
  let C := (1 + 4 * r) * A / (Real.pi * r ^ 2)
  have hη1 : ∀ᶠ i in l, η i < 1 :=
    hη.eventually (gt_mem_nhds (by norm_num))
  have hsmall : ∀ᶠ i in l, C * η i ^ 2 * τ i < δ / 2 := by
    have ht := (tendsto_const_nhds (x := C)).mul ((hη.pow 2).mul hτ)
    have ht' : Tendsto (fun i => C * η i ^ 2 * τ i) l (𝓝 0) := by
      simpa only [mul_assoc, mul_zero] using ht
    exact ht'.eventually (gt_mem_nhds (by positivity))
  have hbound : ∀ᶠ i in l,
      (∀ m w, timeSegmentMargin (R i) δ (η i) m w →
        (∀ j ≤ m, timeOrbit (η i) (f i) j w ∈ R i ∧
          ‖timeOrbit (η i) (f i) j w - w - (((j : ℝ) * η i : ℝ) : ℂ)‖ ≤
            C * η i ^ 2 * τ i) ∧
        (∑ j ∈ Finset.range m, ‖f i (timeOrbit (η i) (f i) j w)‖) ≤
          C * η i ^ 2 * τ i) ∧
      ∀ m (B : Set ℂ), IsOpen B →
        (∀ w ∈ B, timeSegmentMargin (R i) δ (η i) m w) →
        (∀ j ≤ m, DiskSpec.HolomorphicOn B (timeOrbit (η i) (f i) j)) ∧
        DiskSpec.HolomorphicOn B
          (fun w => timeOrbit (η i) (f i) m w - w - (((m : ℝ) * η i : ℝ) : ℂ)) := by
    filter_upwards [hreg, hmass, hη1, hsmall] with i hi harea hηi hsmalli
    rcases hi with ⟨hpos, hnonneg, hf, hstep⟩
    have harea' : (∫⁻ z in R i, ENNReal.ofReal ‖f i z‖) ≤
        ENNReal.ofReal (A * η i ^ 3 * τ i) := harea
    have horbit m w (hw : timeSegmentMargin (R i) δ (η i) m w) :=
      orbit_with_margin hpos hηi.le hδ hnonneg hA hf hstep harea' hw hsmalli
    refine ⟨?_, ?_⟩
    · intro m w hw
      exact ⟨fun j hj => ⟨(horbit m w hw j hj).1, (horbit m w hw j hj).2.1⟩,
        (horbit m w hw m le_rfl).2.2⟩
    · intro m B hB hmargin
      have hh (j : ℕ) (hj : j ≤ m) :
          DiskSpec.HolomorphicOn B (timeOrbit (η i) (f i) j) := by
        refine ⟨hB, ?_⟩
        intro w hw
        induction j with
        | zero => exact differentiableAt_id
        | succ j ih =>
          rw [show timeOrbit (η i) (f i) (j + 1) =
              fun z => timeOrbit (η i) (f i) j z + (η i : ℂ) +
                f i (timeOrbit (η i) (f i) j z) from funext (timeOrbit_succ _ _ _)]
          have hd := ih (Nat.le_of_succ_le hj)
          exact (hd.add_const _).add ((hf.2 _ (horbit m w (hmargin w hw) j (by omega)).1).comp w hd)
      exact ⟨hh, ⟨hB, fun w hw => (((hh m le_rfl).2 w hw).sub differentiableAt_id).sub_const _⟩⟩
  refine ⟨C, by positivity, hbound, ?_⟩
  intro ε hε
  have hτ' : ∀ᶠ i in l, C * τ i < ε := by
    have ht : Tendsto (fun i => C * τ i) l (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul hτ
    exact ht.eventually (gt_mem_nhds hε)
  filter_upwards [hbound, hτ'] with i hi hτi
  intro m w hw
  exact (hi.1 m w hw).2.trans (by
    rw [show C * η i ^ 2 * τ i = C * τ i * η i ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hτi.le (sq_nonneg _))

end YeChenII
