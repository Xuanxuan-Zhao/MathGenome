import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TruncationEnergy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SmallNorm

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IndexGeometry.GEO12.SmallNorm
open WeakCylinders

lemma decay {C b e : ℝ} (hC : 0 < C) (hb : 1 < b) (he : 0 < e) :
    ∃ η : ℝ, 0 < η ∧ ∀ E : ℕ → ℝ≥0∞, E 0 ≤ ENNReal.ofReal η →
      (∀ j : ℕ, E (j+1) ≤ ENNReal.ofReal (C * b^j) * E j ^ (1+e)) →
      Tendsto E atTop (𝓝 0) := by
  have hb' : 0 < b := by linarith
  let q := (b⁻¹) ^ e⁻¹
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb) (by positivity)
  have hqe : q ^ e = b⁻¹ := Real.rpow_inv_rpow (by positivity) he.ne'
  let η := (q / C) ^ e⁻¹
  have hη : 0 < η := by unfold η; positivity
  have hηe : η ^ e = q / C := Real.rpow_inv_rpow (by positivity) he.ne'
  refine ⟨η,hη,?_⟩
  intro E h0 hs
  have bound : ∀ j : ℕ, E j ≤ ENNReal.ofReal (η * q^j) := by
    intro j
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      refine (hs j).trans ((mul_le_mul_right (ENNReal.rpow_le_rpow ih
        (by positivity : 0 ≤ 1+e)) _).trans ?_)
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity), Real.rpow_add (by positivity), Real.rpow_one,
        Real.mul_rpow hη.le (by positivity), hηe, ← Real.rpow_pow_comm hq.le,
        hqe, inv_pow, pow_succ]
      apply le_of_eq
      congr 1
      field_simp
  have ht := ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul η)
  simp only [mul_zero, ENNReal.ofReal_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) bound

variable {n : ℕ}

lemma nested (c : Point n) {r R : ℝ} (hr : 0 ≤ r) (h : r ≤ R) : Q r c ⊆ Q R c := by
  exact prod_mono (Ioo_subset_Ioo (sub_le_sub_left (pow_le_pow_left₀ hr h 2) _) le_rfl)
    (Metric.ball_subset_ball h)

lemma gain_pos (n : ℕ) : 0 < gain n := by unfold gain dimension; positivity

theorem smallNorm_of_iteration (hi : Specs.IndexGeometry.GEO12.SmallNorm.iteration) :
    Specs.IndexGeometry.GEO12.SmallNorm.smallNorm := by
  intro n l L D hl hL hD
  obtain ⟨C,b,hC,hb,hs⟩ := hi n l L D hl hL hD
  obtain ⟨η,hη,hdec⟩ := decay hC hb (gain_pos n)
  refine ⟨η,hη,?_⟩
  intro c A B u hu hn hm
  have h0 : excess c u 0 ≤ mass 1 c u := by
    unfold excess
    rw [show radius 0 = 1 by norm_num [radius], show level 0 = 0 by norm_num [level]]
    apply lintegral_mono_ae
    filter_upwards [hn] with z hz
    simp [truncate, max_eq_left hz]
  have ht := hdec _ (h0.trans hm) (hs hu hn)
  have hz : mass (1/2) c (truncate (1/2) u) = 0 := by
    refine nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds ht
      (Eventually.of_forall fun j => ?_))
    have hr : 1/2 ≤ radius j := le_add_of_nonneg_right (by positivity)
    have hk : level j ≤ 1/2 := by
      unfold level
      gcongr
      exact sub_le_self _ (by positivity)
    unfold excess mass measureOn
    refine le_trans ?_ (lintegral_mono_set (nested c (by norm_num) hr))
    apply lintegral_mono
    intro z
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _)
      (max_le_max (sub_le_sub_left hk _) le_rfl) 2)
  obtain ⟨g,hg,_⟩ := hu.2
  have hmeas := hg.1.aemeasurable.mono_measure (Measure.restrict_mono
    (nested c (r := 1/2) (R := 1) (by norm_num) (by norm_num)) le_rfl)
  have hzero := (lintegral_eq_zero_iff'
    (((hmeas.sub_const (1/2 : ℝ)).max aemeasurable_const).pow_const (2 : ℕ) |>.ennreal_ofReal)).mp hz
  filter_upwards [hzero] with z hz'
  change ENNReal.ofReal (max (u z - 1/2) 0 ^ 2) = 0 at hz'
  have hh := ENNReal.ofReal_eq_zero.mp hz'
  by_contra! h
  rw [max_eq_left (by linarith : 0 ≤ u z - 1/2)] at hh
  exact (sq_pos_of_pos (by linarith : 0 < u z - 1/2)).not_ge hh

lemma level_gap (j : ℕ) : level (j+1) - level j = (1/2 : ℝ)^(j+2) := by
  unfold level
  rw [pow_succ, pow_succ _ (j+1), pow_succ]
  ring

lemma radius_mono (j : ℕ) : radius (j+1) ≤ radius j := by
  unfold radius
  apply add_le_add_right
  rw [pow_succ _ (j+1)]
  exact mul_le_of_le_one_right (by positivity) (by norm_num)

lemma radius_pos (j : ℕ) : 0 < radius j := by unfold radius; positivity

lemma radius_le (j : ℕ) : radius j ≤ 1 := by
  induction j with
  | zero => norm_num [radius]
  | succ j ih => exact (radius_mono j).trans ih

lemma superlevel (c : Point n) (u : Scalar n) (j : ℕ)
    (hm : AEStronglyMeasurable u (measureOn (Q (radius (j+1)) c))) :
    measureOn (Q (radius (j+1)) c) {z | level (j+1) < u z} ≤
      ENNReal.ofReal (16 * 4^j) * excess c u j := by
  let s := {z | level (j+1) < u z}
  let μ := measureOn (Q (radius (j+1)) c)
  have hs : NullMeasurableSet s μ := nullMeasurableSet_lt aemeasurable_const hm.aemeasurable
  have hmeas : μ ≤ measureOn (Q (radius j) c) :=
    Measure.restrict_mono (nested c (radius_pos _).le (radius_mono j)) le_rfl
  change μ s ≤ _
  rw [← show (∫⁻ _z in s, (1 : ℝ≥0∞) ∂μ) = μ s by simp,
      ← lintegral_indicator₀ hs]
  unfold excess mass
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono' hmeas (fun _ => le_rfl))
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ s
  · simp only [indicator_of_mem hz]
    rw [← ENNReal.ofReal_mul (by positivity)]
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have h : (1/2 : ℝ)^(j+2) ≤ truncate (level j) u z := by
      rw [← level_gap]
      exact le_max_of_le_left (sub_le_sub_left (le_refl _) _ |>.trans
        (sub_le_sub_right (le_of_lt (show level (j+1) < u z from hz)) _))
    calc
      (1 : ℝ) = 16 * 4^j * ((1/2 : ℝ)^(j+2))^2 := by
        rw [pow_right_comm, pow_add, show (1/2 : ℝ)^2 = 4⁻¹ by norm_num, inv_pow]
        field_simp
        ring
      _ ≤ _ := by gcongr
  · rw [indicator_of_notMem hz]
    exact zero_le

lemma mass_eq {r : ℝ} {c : Point n} {u : Scalar n}
    (hm : AEStronglyMeasurable u (measureOn (Q r c))) :
    mass r c u = eLpNorm u 2 (measureOn (Q r c)) ^ 2 := by
  have he := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hm
  norm_num at he
  rw [he]
  apply lintegral_congr
  intro z
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

lemma holder_step {c : Point n} {u : Scalar n} {j : ℕ}
    (hm : AEStronglyMeasurable u (measureOn (Q (radius (j+1)) c))) :
    excess c u (j+1) ≤
      eLpNorm (truncate (level j) u) (ENNReal.ofReal (exponent n))
        (measureOn (Q (radius (j+1)) c)) ^ 2 *
      (ENNReal.ofReal (16 * 4^j) * excess c u j) ^ gain n := by
  let s := {z | level (j+1) < u z}
  let μ := measureOn (Q (radius (j+1)) c)
  let v := truncate (level (j+1)) u
  have hs : NullMeasurableSet s μ := nullMeasurableSet_lt aemeasurable_const hm.aemeasurable
  have hv : AEStronglyMeasurable v μ :=
    ((hm.aemeasurable.sub_const _).max aemeasurable_const).aestronglyMeasurable
  have heq : s.indicator v = v := by
    ext z
    by_cases h : z ∈ s
    · exact indicator_of_mem h _
    rw [indicator_of_notMem h]
    exact (max_eq_right (sub_nonpos.mpr (le_of_not_gt h))).symm
  have hd : 0 < dimension n := by unfold dimension; positivity
  have hp : 2 ≤ exponent n := by
    unfold exponent
    linarith [show 0 < 2 / dimension n by positivity]
  have hp' : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (exponent n) := by
    simpa using ENNReal.ofReal_le_ofReal hp
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp' (hv.restrict (s := s))
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hs, heq, Measure.restrict_apply_univ,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ exponent n), ENNReal.toReal_ofNat] at h
  unfold excess
  rw [mass_eq hv]
  refine le_trans (pow_le_pow_left₀ zero_le h 2) ?_
  rw [mul_pow, ← ENNReal.rpow_mul_natCast, Nat.cast_ofNat,
    show (1/2 - 1/exponent n)*2 = gain n by unfold gain exponent; field_simp; ring]
  refine mul_le_mul' (pow_le_pow_left₀ zero_le ?_ 2)
    (ENNReal.rpow_le_rpow (superlevel c u j hm) (gain_pos n).le)
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  apply eLpNorm_mono hv
  intro z
  have hk : level j ≤ level (j+1) := by rw [← sub_nonneg, level_gap]; positivity
  simp only [v, truncate, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ (0 : ℝ))]
  exact max_le_max (sub_le_sub_left hk _) le_rfl

lemma combine_step {C : ℝ} (hC : 0 < C) (j : ℕ) (E : ℝ≥0∞) :
    ENNReal.ofReal (C * 4^j) * E * (ENNReal.ofReal (16 * 4^j) * E) ^ gain n =
    ENNReal.ofReal (C * 16 ^ gain n * (4 * 4 ^ gain n)^j) * E ^ (1 + gain n) := by
  have he := (gain_pos n).le
  rw [ENNReal.mul_rpow_of_nonneg _ _ he, ENNReal.ofReal_rpow_of_nonneg (by positivity) he,
      ENNReal.rpow_add_of_nonneg _ _ (by norm_num) he, ENNReal.rpow_one,
      mul_mul_mul_comm, ← ENNReal.ofReal_mul (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_pow_comm (by positivity),
      mul_pow, mul_mul_mul_comm C]

/-- Quantitative requirements on the sequence of smooth cutoffs. -/
def Cutoffs : Prop :=
  ∀ (n : ℕ) (D : ℝ), 0 ≤ D → ∃ K : ℝ, 0 < K ∧ ∀ (c : Point n) (j : ℕ),
    ∃ χ : Scalar n, Cutoff 1 c χ ∧ (∀ z ∈ Q (radius (j+1)) c, χ z = 1) ∧
      ∀ y : Scalar n, cutoffCost (Q 1 c) D χ y ≤
        ENNReal.ofReal (K * 4^j) * mass (radius j) c y ∧
        mass 1 c (χ * y) ≤ mass (radius j) c y

lemma inner_lp (hp : Specs.IndexGeometry.GEO12.SmallNorm.parabolic)
    (hc : Cutoffs) (n : ℕ) (l L D : ℝ) (hl : 0 < l) (hL : l ≤ L) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : Point n} {A : Diffusion n} {B : Field n} {u : Scalar n},
      Subsolution (Q 1 c) l L D A B u → ∀ j : ℕ,
      eLpNorm (truncate (level j) u) (ENNReal.ofReal (exponent n))
        (measureOn (Q (radius (j+1)) c)) ^ 2 ≤
      ENNReal.ofReal (C * 4^j) * excess c u j := by
  obtain ⟨K,hK,hχ⟩ := hc n D hD
  obtain ⟨C,hC,hen⟩ := TruncationEnergy.energy n l L hl hL
  obtain ⟨S,hS,hs⟩ := hp n
  refine ⟨S * (C * K + 1), by positivity, ?_⟩
  intro c A B u hu j
  let y := truncate (level j) u
  have hy : Subsolution (Q 1 c) l L D A B y :=
    TruncationEnergy.positivePart (by norm_num) hu (level j)
  obtain ⟨χ,hcut,hone,hcost⟩ := hχ c j
  obtain ⟨g,hg,hg'⟩ := hen (by norm_num) hy
    (Eventually.of_forall (TruncationEnergy.truncate_nonneg _ _)) χ hcut
  have hsp : ∃ T ⊆ Metric.ball c.2 1, IsCompact T ∧
      ∀ᵐ z ∂measureOn (Q 1 c), z.2 ∉ T → (χ * y) z = 0 := by
    obtain ⟨_,_,T,hT,hcomp,ht⟩ := hcut.2.2
    refine ⟨T,hT,hcomp,?_⟩
    filter_upwards [ae_restrict_mem (show MeasurableSet (Q 1 c) from
      (isOpen_Ioo.prod Metric.isOpen_ball).measurableSet)] with z hz hn
    have hzero : χ z = 0 := by
      by_contra h
      exact hn (ht ⟨subset_tsupport χ h,hz⟩).2
    simp [hzero]
  have heq : y =ᵐ[measureOn (Q (radius (j+1)) c)] χ * y := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Q (radius (j+1)) c) from
      (isOpen_Ioo.prod Metric.isOpen_ball).measurableSet)] with z hz
    simp [hone z hz]
  rw [eLpNorm_congr_ae heq]
  have hμ : measureOn (Q (radius (j+1)) c) ≤ measureOn (Q 1 c) :=
    Measure.restrict_mono (nested c (radius_pos _).le (radius_le _)) le_rfl
  refine (pow_le_pow_left₀ zero_le (eLpNorm_mono_measure _ hμ) 2).trans
    ((hs 1 c _ _ (by norm_num) hg hsp).trans ?_)
  refine (mul_le_mul_right (add_le_add (hg'.trans
    (mul_le_mul_right (hcost y).1 _)) (hcost y).2) _).trans ?_
  unfold excess
  rw [← mul_assoc (ENNReal.ofReal C), ← ENNReal.ofReal_mul hC.le,
    ← add_one_mul, ← mul_assoc, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity)
    (by norm_num), ← ENNReal.ofReal_mul hS.le]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  have h4 : (1 : ℝ) ≤ 4^j := one_le_pow₀ (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left h4 hS.le]

theorem iteration_of_parabolic (hp : Specs.IndexGeometry.GEO12.SmallNorm.parabolic)
    (hc : Cutoffs) : Specs.IndexGeometry.GEO12.SmallNorm.iteration := by
  intro n l L D hl hL hD
  obtain ⟨C,hC,h⟩ := inner_lp hp hc n l L D hl hL hD
  have hb := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 4) (gain_pos n)
  refine ⟨C * 16 ^ gain n,4 * 4 ^ gain n,by positivity,by linarith,?_⟩
  intro c A B u hu _ j
  obtain ⟨_,hg,_⟩ := hu.2
  have hm := hg.1.mono_measure (Measure.restrict_mono
    (nested c (radius_pos (j+1)).le (radius_le _)) le_rfl)
  rw [← combine_step hC]
  exact (holder_step hm).trans (mul_le_mul_left (h hu j) _)

open scoped ContDiff
open TruncationEnergy

def ramp (p : Scalar n) (a b : ℝ) : Scalar n := fun z => slope 0 (b * (a - p z))

lemma ramp_smooth {p : Scalar n} (hp : ContDiff ℝ ∞ p) (a b : ℝ) :
    ContDiff ℝ ∞ (ramp p a b) :=
  (slope_smooth 0).comp (contDiff_const.mul (contDiff_const.sub hp))

lemma ramp_bound {p : Scalar n} (hp : ContDiff ℝ ∞ p) :
    ∃ M : ℝ, 0 < M ∧ ∀ a b : ℝ, 0 ≤ b → ∀ z, ‖z‖ ≤ 1 →
      ‖fderiv ℝ (ramp p a b) z‖ ≤ M * b := by
  obtain ⟨C,hC⟩ := slope_deriv_bound 0 0
  simp only [sub_zero] at hC
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : Point n) 1).exists_bound_of_continuousOn
    (hp.continuous_fderiv (by simp)).continuousOn
  refine ⟨(|C|+1) * (|K|+1),by positivity,?_⟩
  intro a b hb z hz
  have h1 := hp.differentiable (by simp) z
  have h2 := (slope_smooth 0).differentiable (by simp)
  let g := fun x => b * (a - p x)
  change ‖fderiv ℝ (slope 0 ∘ g) z‖ ≤ _
  rw [fderiv_comp z (h2 _) ((h1.const_sub a).const_mul b)]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [fderiv_const_mul (h1.const_sub a), fderiv_const_sub, norm_smul, norm_neg,
    Real.norm_eq_abs, abs_of_nonneg hb, ← norm_deriv_eq_norm_fderiv, mul_assoc, mul_comm (|K|+1) b]
  apply mul_le_mul (le_trans (hC _) (by linarith [le_abs_self C])) _ (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left ((hK z (by simpa using hz)).trans
    (by linarith [le_abs_self K])) hb

def timeP (n : ℕ) : Scalar n := fun z => -z.1
def spaceP (n : ℕ) : Scalar n := fun z => ‖z.2‖^2

lemma time_smooth (n : ℕ) : ContDiff ℝ ∞ (timeP n) := contDiff_fst.neg
lemma space_smooth (n : ℕ) : ContDiff ℝ ∞ (spaceP n) := contDiff_snd.norm_sq ℝ

def profile (n : ℕ) (a b : ℝ) := ramp (timeP n) a b * ramp (spaceP n) a b

lemma profile_smooth (n : ℕ) (a b : ℝ) : ContDiff ℝ ∞ (profile n a b) :=
  (ramp_smooth (time_smooth n) a b).mul (ramp_smooth (space_smooth n) a b)

lemma profile_range (a b : ℝ) (z : Point n) : profile n a b z ∈ Icc (0 : ℝ) 1 := by
  exact ⟨mul_nonneg (slope_range _ _).1 (slope_range _ _).1,
    (mul_le_of_le_one_right (slope_range _ _).1 (slope_range _ _).2).trans (slope_range _ _).2⟩

lemma profile_bound (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ a b : ℝ, 0 ≤ b → ∀ z : Point n, ‖z‖ ≤ 1 →
      ‖fderiv ℝ (profile n a b) z‖ ≤ M * b := by
  obtain ⟨M,hM,h1⟩ := ramp_bound (time_smooth n)
  obtain ⟨N,hN,h2⟩ := ramp_bound (space_smooth n)
  refine ⟨N+M,by positivity,?_⟩
  intro a b hb z hz
  unfold profile
  rw [fderiv_mul ((ramp_smooth (time_smooth n) a b).differentiable (by simp) z)
    ((ramp_smooth (space_smooth n) a b).differentiable (by simp) z),add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (slope_norm _ _)).trans (h2 a b hb z hz)
  · rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (slope_norm _ _)).trans (h1 a b hb z hz)

def centered (c : Point n) (r b : ℝ) : Scalar n := fun z => profile n (r^2) b (z - c)

lemma centered_support (c : Point n) {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) :
    tsupport (centered c r b) ⊆ Ici (c.1 - r^2) ×ˢ Metric.closedBall c.2 r := by
  apply closure_minimal _ (isClosed_Ici.prod Metric.isClosed_closedBall)
  intro z hz
  change profile n _ _ _ ≠ 0 at hz
  rw [profile,Pi.mul_apply] at hz
  constructor
  · by_contra h
    change ¬ c.1 - r^2 ≤ z.1 at h
    apply hz
    apply mul_eq_zero_of_left
    apply Real.smoothTransition.zero_of_nonpos
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    apply mul_nonpos_of_nonneg_of_nonpos hb
    simp only [timeP,Prod.fst_sub]
    linarith
  · rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra! h
    apply hz
    apply mul_eq_zero_of_right
    apply Real.smoothTransition.zero_of_nonpos
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    exact mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr (pow_le_pow_left₀ hr.le h.le 2))

lemma centered_one (c : Point n) {r R b : ℝ} (hb : 0 ≤ b)
    (hg : 1 ≤ b * (r^2 - R^2)) {z : Point n} (hz : z ∈ Q R c) :
    centered c r b z = 1 := by
  have aux (p : Scalar n) (hp : p (z-c) ≤ R^2) : ramp p (r^2) b (z-c) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    simp only [Nat.cast_zero,zero_add,one_mul]
    exact hg.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hp _) hb)
  have ht : timeP n (z-c) ≤ R^2 := by
    simp only [timeP, Prod.fst_sub]
    linarith [hz.1.1]
  have hx := hz.2
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hs : spaceP n (z-c) ≤ R^2 := pow_le_pow_left₀ (norm_nonneg _) hx.le _
  simp only [centered,profile,Pi.mul_apply,aux _ ht,aux _ hs,one_mul]

lemma centered_bound (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ c : Point n, ∀ r b : ℝ, 0 ≤ b → ∀ z ∈ Q 1 c,
      ‖fderiv ℝ (centered c r b) z‖ ≤ M * b := by
  obtain ⟨M,hM,h⟩ := profile_bound n
  refine ⟨M,hM,?_⟩
  intro c r b hb z hz
  have hz' : ‖z - c‖ ≤ 1 := by
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs, max_le_iff,abs_le]
    have ht := hz.1
    have hx := hz.2
    rw [Metric.mem_ball, dist_eq_norm] at hx
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hx.le⟩
  change ‖fderiv ℝ (profile n (r^2) b ∘ (fun x => id x-c)) z‖ ≤ _
  rw [fderiv_comp z ((profile_smooth _ _ _).differentiable (by simp) _)
    ((differentiableAt_id (𝕜 := ℝ) (x := z)).sub_const c)]
  rw [fderiv_sub_const, fderiv_id]
  exact h (r^2) b hb (z-c) hz'

lemma cost_bound {χ : Scalar n} {D M : ℝ} {j : ℕ} {z : Point n}
    (hM : 0 < M) (h : ‖fderiv ℝ χ z‖ ≤ M * (8 * 2^j))
    (hz : χ z ∈ Icc (0 : ℝ) 1) :
    |fderiv ℝ χ z (1, 0)| + ‖dx χ z‖^2 + D^2 * (χ z)^2 ≤
      (8*M + (8*M)^2 + D^2) * 4^j := by
  have ht : |fderiv ℝ χ z (1,0)| ≤ M * (8 * 2^j) := by
    apply le_trans _ h
    simpa [Prod.norm_def] using (fderiv ℝ χ z).le_opNorm (1,0)
  have hx : ‖dx χ z‖ ≤ M * (8 * 2^j) := by
    refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) (le_trans ?_ h)
    exact mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one _ _ _)
  rw [add_mul,add_mul]
  refine add_le_add (add_le_add (ht.trans ?_)
    ((pow_le_pow_left₀ (norm_nonneg _) hx 2).trans ?_)) ?_
  · rw [← mul_assoc,mul_comm M]
    gcongr
    norm_num
  · rw [← mul_assoc,mul_comm M,mul_pow,pow_right_comm]
    norm_num
  · exact mul_le_mul_of_nonneg_left
      ((pow_le_one₀ hz.1 hz.2).trans (one_le_pow₀ (by norm_num))) (sq_nonneg _)

lemma localize {c : Point n} {r : ℝ} {χ : Scalar n}
    (hs : tsupport χ ∩ Q 1 c ⊆ Q r c) {f g : Point n → ℝ≥0∞}
    (hzero : ∀ z ∉ tsupport χ, f z = 0)
    (h : ∀ z ∈ Q 1 c, f z ≤ g z) :
    (∫⁻ z, f z ∂measureOn (Q 1 c)) ≤ ∫⁻ z, g z ∂measureOn (Q r c) := by
  unfold measureOn
  rw [← lintegral_indicator (show MeasurableSet (Q r c) from
    (isOpen_Ioo.prod Metric.isOpen_ball).measurableSet)]
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s := Q 1 c)) (fun _ => le_rfl))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (Q 1 c) from
    (isOpen_Ioo.prod Metric.isOpen_ball).measurableSet)] with z hz
  by_cases hm : z ∈ tsupport χ
  · rw [indicator_of_mem (hs ⟨hm,hz⟩)]
    exact h _ hz
  · rw [hzero z hm]
    exact zero_le

lemma cutoff_estimates {c : Point n} {χ : Scalar n} {j : ℕ} {M : ℝ} (D : ℝ)
    (hs : tsupport χ ∩ Q 1 c ⊆ Q (radius j) c)
    (hM : 0 < M) (hd : ∀ z ∈ Q 1 c, ‖fderiv ℝ χ z‖ ≤ M * (8 * 2^j))
    (hr : ∀ z ∈ Q 1 c, χ z ∈ Icc (0 : ℝ) 1) (y : Scalar n) :
    cutoffCost (Q 1 c) D χ y ≤
      ENNReal.ofReal ((8*M + (8*M)^2 + D^2) * 4^j) * mass (radius j) c y ∧
      mass 1 c (χ * y) ≤ mass (radius j) c y := by
  constructor
  · unfold mass cutoffCost
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply localize hs
    · intro z hz
      simp [dx, fderiv_of_notMem_tsupport ℝ hz, image_eq_zero_of_notMem_tsupport hz]
    · intro z hz
      rw [← ENNReal.ofReal_mul (by positivity), mul_comm _ (y z ^ 2)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (cost_bound hM (hd z hz) (hr z hz)) (sq_nonneg _))
  · apply localize hs
    · intro z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
    · intro z hz
      simp only [Pi.mul_apply,mul_pow]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (hr z hz).1 (hr z hz).2))

theorem cutoffs : Cutoffs := by
  intro n D _
  obtain ⟨M,hM,hd⟩ := centered_bound n
  refine ⟨8*M + (8*M)^2 + D^2,by positivity,?_⟩
  intro c j
  let r := (radius j + radius (j+1)) / 2
  let b : ℝ := 8 * 2^j
  have hb : 0 < b := by unfold b; positivity
  have hgap : r - radius (j+1) = (1/2 : ℝ)^(j+3) := by
    unfold r radius
    rw [pow_succ _ (j+2),pow_succ _ (j+1)]
    ring
  have hlt : radius (j+1) < r := sub_pos.mp (hgap.symm ▸ by positivity)
  have hr := (radius_pos _).trans hlt
  have hR : r < radius j := by unfold r at *; linarith
  have h1 := hR.trans_le (radius_le _)
  have hg : 1 ≤ b * (r^2 - radius (j+1)^2) := by
    have hsum : 1 ≤ r + radius (j+1) := by
      have hhalf : 1/2 ≤ radius (j+1) := le_add_of_nonneg_right (by positivity)
      linarith
    rw [sq_sub_sq, ← mul_assoc,hgap]
    have he : b * (1/2 : ℝ)^(j+3) = 1 := by
      unfold b
      rw [one_div, inv_pow, pow_add]
      field_simp
      ring
    rw [mul_right_comm, he, one_mul]
    exact hsum
  have hs := centered_support c hr hb.le
  have hc : Cutoff 1 c (centered c r b) := by
    refine ⟨(profile_smooth n _ _).comp (contDiff_id.sub contDiff_const),
      fun z _ => profile_range _ _ _,c.1 - r^2,by nlinarith,Metric.closedBall c.2 r,
      Metric.closedBall_subset_ball h1,isCompact_closedBall _ _,?_⟩
    exact inter_subset_left.trans hs
  have hsub : tsupport (centered c r b) ∩ Q 1 c ⊆ Q (radius j) c := by
    intro z hz
    have hz' := hs hz.1
    have ht : c.1 - r^2 ≤ z.1 := hz'.1
    exact ⟨⟨by nlinarith,hz.2.1.2⟩,Metric.closedBall_subset_ball hR hz'.2⟩
  exact ⟨_,hc,fun _ hz => centered_one c hb.le hg hz,
    cutoff_estimates D hsub hM (hd c r b hb.le) hc.2.1⟩

theorem smallNorm_of_parabolic (hp : Specs.IndexGeometry.GEO12.SmallNorm.parabolic) :
    Specs.IndexGeometry.GEO12.SmallNorm.smallNorm :=
  smallNorm_of_iteration (iteration_of_parabolic hp cutoffs)


def spatialPower (n : ℕ) := dimension n / (dimension n - 2)

lemma dim_gt (n : ℕ) : 2 < dimension n := lt_of_lt_of_le (by norm_num : (2:ℝ) < 3) (le_max_right _ _)

lemma interpolate_slice {ν : Measure (Space n)} {v : Space n → ℝ}
    (hv : AEStronglyMeasurable v ν) :
    (∫⁻ x, ‖v x‖ₑ ^ exponent n ∂ν) ≤
    (∫⁻ x, ENNReal.ofReal ((v x)^2) ∂ν) ^ (2/dimension n) *
    (∫⁻ x, ‖v x‖ₑ ^ (2 * spatialPower n) ∂ν) ^ (1 / spatialPower n) := by
  have hd := dim_gt n
  have hd' : 0 < dimension n := by linarith
  have hc : Real.HolderConjugate (dimension n / 2) (spatialPower n) := by
    refine Real.holderConjugate_iff.mpr ⟨by linarith,?_⟩
    unfold spatialPower
    rw [inv_div, inv_div]
    field_simp
    ring
  let f := fun x => ‖v x‖ₑ ^ (4 / dimension n)
  let g := fun x => ‖v x‖ₑ ^ (2 : ℝ)
  have hf : AEMeasurable f ν := hv.enorm.pow_const _
  have hg : AEMeasurable g ν := hv.enorm.pow_const _
  have he (x) : ‖v x‖ₑ ^ exponent n = (f*g) x := by
    unfold f g
    rw [Pi.mul_apply,← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by norm_num)]
    congr 1
    unfold exponent
    ring
  have h1 (x) : f x ^ (dimension n / 2) = ENNReal.ofReal (v x ^ 2) := by
    unfold f
    rw [← ENNReal.rpow_mul,show 4 / dimension n * (dimension n / 2) = 2 by field_simp; ring,
      ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      Real.norm_eq_abs,sq_abs]
  have h2 (x) : g x ^ spatialPower n = ‖v x‖ₑ ^ (2 * spatialPower n) :=
    (ENNReal.rpow_mul _ _ _).symm
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hc hf hg
  simp_rw [h1,h2,show 1 / (dimension n / 2) = 2 / dimension n by ring] at h
  simp_rw [he]
  exact h

def mixed (R : ℝ) (c : Point n) (u : Scalar n) :=
  ∫⁻ t in Ioo (c.1 - R^2) c.1,
    (∫⁻ x in Metric.ball c.2 R, ‖u (t,x)‖ₑ ^ (2 * spatialPower n)) ^ (1 / spatialPower n)

lemma interpolate_time {R : ℝ} {c : Point n} {u : Scalar n}
    (hu : AEStronglyMeasurable u (measureOn (Q R c))) :
    (∫⁻ z, ‖u z‖ₑ ^ exponent n ∂measureOn (Q R c)) ≤
    sliceSup R c u ^ (2/dimension n) * mixed R c u := by
  let μ := (volume : Measure ℝ).restrict (Ioo (c.1 - R^2) c.1)
  let ν := (volume : Measure (Space n)).restrict (Metric.ball c.2 R)
  have he : measureOn (Q R c) = μ.prod ν := (Measure.prod_restrict _ _).symm
  rw [he] at hu ⊢
  have hv : AEMeasurable (fun z => ‖u z‖ₑ ^ (2 * spatialPower n)) (μ.prod ν) :=
    hu.enorm.pow_const _
  have hm := hv.lintegral_prod_right'.pow_const (1 / spatialPower n)
  unfold mixed
  rw [lintegral_prod _ (hu.enorm.pow_const _), ← lintegral_const_mul'' _ hm]
  have hs : ∀ᵐ t ∂μ, (∫⁻ x, ENNReal.ofReal (u (t,x)^2) ∂ν) ≤ sliceSup R c u :=
    ENNReal.ae_le_essSup _
  apply lintegral_mono_ae
  filter_upwards [hs,hu.prodMk_left] with t ht hmeas
  exact (interpolate_slice hmeas).trans (mul_le_mul_left
    (ENNReal.rpow_le_rpow ht (by unfold dimension; positivity)) _)

def SpatialEstimate : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (c : Point n) (u : Scalar n) (g : Field n),
    0 < R → LocalEnergy (Q R c) u g →
    (∃ K ⊆ Metric.ball c.2 R, IsCompact K ∧
      ∀ᵐ z ∂measureOn (Q R c), z.2 ∉ K → u z = 0) →
    mixed R c u ≤ ENNReal.ofReal C * (eLpNorm g 2 (measureOn (Q R c)) ^ 2 + mass R c u)

lemma numeric_interpolation {e C : ℝ} (he : 0 < e) (hC : 0 < C)
    {s m a : ℝ≥0∞} (hm : m ≤ ENNReal.ofReal C * a) :
    (s ^ e * m) ^ (1+e)⁻¹ ≤ ENNReal.ofReal (C ^ (1+e)⁻¹) * (s+a) := by
  rw [← ENNReal.ofReal_rpow_of_nonneg hC.le (by positivity)]
  apply (ENNReal.rpow_le_rpow_iff (by positivity : 0 < 1+e)).mp
  rw [ENNReal.rpow_inv_rpow (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.rpow_inv_rpow (by positivity), ENNReal.rpow_add_of_nonneg _ _ (by norm_num) he.le,
    ENNReal.rpow_one,← mul_assoc, mul_comm _ ((s+a)^e)]
  exact mul_le_mul' (ENNReal.rpow_le_rpow le_self_add he.le)
    (hm.trans (mul_le_mul_right le_add_self _))

theorem parabolic_of_spatial (hs : SpatialEstimate) :
    Specs.IndexGeometry.GEO12.SmallNorm.parabolic := by
  intro n
  obtain ⟨C,hC,h⟩ := hs n
  have hd : 0 < dimension n := by linarith [dim_gt n]
  have hp : 0 < exponent n := by unfold exponent; positivity
  refine ⟨C ^ (1 + 2/dimension n)⁻¹, by positivity,?_⟩
  intro R c u g hR hu hK
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hu.1, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul_natCast,
    Nat.cast_ofNat, show 1/exponent n * 2 = (1 + 2/dimension n)⁻¹ by
      unfold exponent
      field_simp, add_assoc]
  exact (ENNReal.rpow_le_rpow (interpolate_time hu.1) (by positivity)).trans
    (numeric_interpolation (by positivity) hC (h R c u g hR hu hK))


lemma scale_value {U : Set (Point n)} {l L D a : ℝ} {A : Diffusion n} {B : Field n}
    {u : Scalar n} (h : Subsolution U l L D A B u) (ha : 0 ≤ a) :
    Subsolution U l L D A B (fun z => a * u z) := by
  obtain ⟨hc,g,hg,hs⟩ := h
  refine ⟨hc,a • g,?_,?_⟩
  · rw [show (fun z => a * u z) = affineTime a 0 0 u by ext; simp [affineTime]]
    exact affine_local hg a 0 0
  intro φ hφ hn
  refine le_trans (le_of_eq ?_) (mul_nonpos_of_nonneg_of_nonpos ha (hs φ hφ hn))
  unfold WeakCylinders.residual
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have he : ((0, A z ((a • g) z)) : Point n) = a • ((0, A z (g z)) : Point n) := by
    simp [Prod.smul_mk]
  rw [he, map_smul, Pi.smul_apply, real_inner_smul_right]
  simp only [Pi.zero_apply, smul_eq_mul]
  ring

def UnitBound : Prop :=
  ∀ (n : ℕ) (l L D : ℝ), 0 < l → l ≤ L → 0 ≤ D →
    ∃ C : ℝ, 0 < C ∧
      ∀ {c : Point n} {A : Diffusion n} {B : Field n} {u : Scalar n},
      Subsolution (Q 1 c) l L D A B u → (∀ᵐ z ∂measureOn (Q 1 c), 0 ≤ u z) →
      ∀ᵐ z ∂measureOn (Q (1/2) c), ENNReal.ofReal (u z) ≤
        ENNReal.ofReal C * eLpNorm u 2 (measureOn (Q 1 c))

theorem unit_of_smallNorm (hs : Specs.IndexGeometry.GEO12.SmallNorm.smallNorm) :
    UnitBound := by
  intro n l L D hl hL hD
  obtain ⟨η,hη,h⟩ := hs n l L D hl hL hD
  let C := (Real.sqrt η)⁻¹
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro c A B u hu hn
  obtain ⟨g,hg,_⟩ := hu.2
  let m := eLpNorm u 2 (measureOn (Q 1 c))
  by_cases htop : m = ⊤
  · change ∀ᵐ z ∂_, ENNReal.ofReal (u z) ≤ ENNReal.ofReal C * m
    rw [htop,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact Eventually.of_forall fun _ => le_top
  by_cases hzero : m = 0
  · have hz := (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hzero
    have hμ : measureOn (Q (1/2) c) ≤ measureOn (Q 1 c) :=
      Measure.restrict_mono (nested c (by norm_num) (by norm_num)) le_rfl
    filter_upwards [hz.filter_mono (ae_mono hμ)] with z hz'
    simp [hz']
  have hm := ENNReal.toReal_pos hzero htop
  let a := Real.sqrt η / m.toReal
  have ha : 0 < a := by unfold a; positivity
  have hmass : mass 1 c (fun z => a * u z) ≤ ENNReal.ofReal η := by
    rw [mass_eq (hg.1.const_mul a)]
    change eLpNorm (a • u) 2 _ ^ 2 ≤ _
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos ha]
    change (ENNReal.ofReal a * m)^2 ≤ _
    rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul ha.le,
      ← ENNReal.ofReal_pow (by positivity)]
    unfold a
    rw [div_mul_cancel₀ _ hm.ne',Real.sq_sqrt hη.le]
  have hb := h (scale_value hu ha.le) (hn.mono fun _ hz => mul_nonneg ha.le hz) hmass
  filter_upwards [hb] with z hz
  change ENNReal.ofReal (u z) ≤ ENNReal.ofReal C * m
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hC.le]
  apply ENNReal.ofReal_le_ofReal
  have he : a * (C * m.toReal) = 1 := by
    have hη' := Real.sqrt_pos.mpr hη
    unfold a C
    field_simp
  exact le_of_mul_le_mul_left (hz.trans (by linarith)) ha


lemma restrict_subsolution {U V : Set (Point n)} {l L D : ℝ} {A : Diffusion n} {B : Field n}
    {u : Scalar n} (h : Subsolution U l L D A B u) (hs : V ⊆ U) :
    Subsolution V l L D A B u := by
  have hμ : measureOn V ≤ measureOn U := Measure.restrict_mono hs le_rfl
  obtain ⟨⟨hl,hL,hD,hA,hB,hAB⟩,g,⟨hu,hg,hK,hw⟩,hsub⟩ := h
  have hi (φ : Scalar n) (hφ : Test V φ) (f : Scalar n)
      (hf : ∀ z ∉ tsupport φ, f z = 0) :
      (∫ z, f z ∂measureOn V) = ∫ z, f z ∂measureOn U := by
    unfold measureOn
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := V)
      (fun z hz => hf z fun h => hz (hφ.2.2 h)),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      (fun z hz => hf z fun h => hz (hs (hφ.2.2 h)))]
  have ht {φ : Scalar n} (hφ : Test V φ) : Test U φ :=
    ⟨hφ.1,hφ.2.1,hφ.2.2.trans hs⟩
  refine ⟨⟨hl,hL,hD,hA.mono_measure hμ,hB.mono_measure hμ,hAB.filter_mono (ae_mono hμ)⟩,
    g,⟨hu.mono_measure hμ,hg.mono_measure hμ,fun K h => hK K (h.trans hs),?_⟩,?_⟩
  · intro φ hp v
    rw [hi φ hp _ (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]),
      hi φ hp _ (fun z hz => by simp [fderiv_of_notMem_tsupport ℝ hz])]
    exact hw φ (ht hp) v
  · intro φ hp hn
    unfold WeakCylinders.residual
    rw [hi φ hp _ (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz,
      fderiv_of_notMem_tsupport ℝ hz])]
    exact hsub φ (ht hp) hn

lemma gap_cover {r R : ℝ} (hr : 0 < r) (hR : r < R) (c : Point n) (p : Point n → Prop)
    (h : ∀ a, Q (R-r) a ⊆ Q R c → ∀ᵐ z ∂measureOn (Q ((R-r)/2) a), p z) :
    ∀ᵐ z ∂measureOn (Q r c), p z := by
  have hd := sub_pos.mpr hR
  let I := {a : Point n // Q (R-r) a ⊆ Q R c}
  let U := fun a : I => Q ((R-r)/2) a.val
  have hcov : Q r c ⊆ ⋃ a, U a := by
    intro z hz
    let t := min c.1 (z.1 + (R-r)^2 / 8)
    have ht : z.1 < t := lt_min hz.1.2 (by nlinarith [sq_pos_of_pos hd])
    have ht' : t ≤ c.1 := min_le_left _ _
    have ha : Q (R-r) (t,z.2) ⊆ Q R c := by
      intro y hy
      have hyt : t - (R-r)^2 < y.1 := hy.1.1
      have hyx : dist y.2 z.2 < R-r := hy.2
      have hzx : dist z.2 c.2 < r := hz.2
      exact ⟨⟨by nlinarith [hz.1.1],lt_of_lt_of_le hy.1.2 ht'⟩,
        Metric.mem_ball.mpr (by linarith [dist_triangle y.2 z.2 c.2])⟩
    refine mem_iUnion.mpr ⟨⟨(t,z.2),ha⟩,⟨?_,ht⟩,Metric.mem_ball_self (by positivity)⟩
    change t - ((R-r)/2)^2 < z.1
    nlinarith [show t ≤ z.1 + (R-r)^2 / 8 from min_le_right _ _,sq_pos_of_pos hd]
  obtain ⟨s,hcount,hsub⟩ := (HereditarilyLindelofSpace.isLindelof _).elim_countable_subcover
    U (fun _ => isOpen_Ioo.prod Metric.isOpen_ball) hcov
  have hμ : measureOn (Q r c) ≤ measureOn (⋃ a ∈ s, U a) := Measure.restrict_mono hsub le_rfl
  exact Filter.Eventually.filter_mono (ae_mono hμ)
    ((ae_restrict_biUnion_iff U hcount p).mpr fun a _ => h a.val a.property)

def HalfBound : Prop :=
  ∀ (n : ℕ) (l L D : ℝ), 0 < l → l ≤ L → 0 ≤ D →
    ∃ C : ℝ, 0 < C ∧
      ∀ {c : Point n} {A : Diffusion n} {B : Field n} {u : Scalar n} {R d : ℝ},
      0 < R → R * d ≤ D →
      Subsolution (Q R c) l L d A B u → (∀ᵐ z ∂measureOn (Q R c), 0 ≤ u z) →
      ∀ᵐ z ∂measureOn (Q (R/2) c), ENNReal.ofReal (u z) ≤
        ENNReal.ofReal (C * R ^ (-((n : ℝ)+2)/2)) * eLpNorm u 2 (measureOn (Q R c))

theorem scaled_of_half (hs : HalfBound) : Specs.IndexGeometry.GEO12.SmallNorm.scaled := by
  intro n l L D hl hL hD
  obtain ⟨C,hC,h⟩ := hs n l L D hl hL hD
  refine ⟨C,hC,?_⟩
  intro c A B u r R d hr hR hd hu hn
  apply gap_cover hr hR
  intro a ha
  have hm : measureOn (Q (R-r) a) ≤ measureOn (Q R c) := Measure.restrict_mono ha le_rfl
  have hd' : (R-r)*d ≤ D := by nlinarith [hu.1.2.2.1]
  filter_upwards [h (sub_pos.mpr hR) hd' (restrict_subsolution hu ha)
    (hn.filter_mono (ae_mono hm))] with z hz
  exact hz.trans (mul_le_mul_right (eLpNorm_mono_measure u hm) _)

section Scaling
variable {R : ℝ}

def dilation (n : ℕ) (hR : 0 < R) : Point n ≃L[ℝ] Point n where
  toFun z := ((R^2) • z.1, R • z.2)
  invFun z := ((R^2)⁻¹ • z.1, R⁻¹ • z.2)
  left_inv z := by simp [inv_smul_smul₀ hR.ne',hR.ne']
  right_inv z := by simp [smul_inv_smul₀ hR.ne',hR.ne']
  map_add' x y := by simp [smul_add,mul_add]
  map_smul' a x := by simp [smul_comm a,mul_left_comm]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def jac (n : ℕ) (R : ℝ) := ENNReal.ofReal ((R^(n+2))⁻¹)

lemma dil_emb (hR : 0 < R) : MeasurableEmbedding (dilation n hR) :=
  (dilation n hR).toHomeomorph.measurableEmbedding

lemma dil_map (hR : 0 < R) :
    (volume : Measure (Point n)).map (dilation n hR) = jac n R • volume := by
  change Measure.map (Prod.map (fun t : ℝ => (R^2) • t) (fun x : Space n => R • x))
    (volume.prod volume) = _ • (volume.prod volume)
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_addHaar_smul _ (pow_ne_zero 2 hR.ne'), Measure.map_addHaar_smul _ hR.ne',
    Measure.prod_smul_left, Measure.prod_smul_right,smul_smul]
  simp only [Module.finrank_self,finrank_euclideanSpace_fin,pow_one,
    abs_of_pos (by positivity : 0 < (R^2)⁻¹),abs_of_pos (by positivity : 0 < (R^n)⁻¹)]
  rw [← ENNReal.ofReal_mul (by positivity),mul_comm,← mul_inv,← pow_add]
  rfl

lemma dil_preimage (hR : 0 < R) (c : Point n) (r : ℝ) :
    dilation n hR ⁻¹' Q (R*r) (dilation n hR c) = Q r c := by
  ext z
  change ((R^2 * c.1 - (R*r)^2 < R^2 * z.1 ∧ R^2 * z.1 < R^2 * c.1) ∧
    dist (R • z.2) (R • c.2) < R*r) ↔ _
  rw [mul_pow,← mul_sub, mul_lt_mul_iff_right₀ (by positivity : 0 < R^2),
    mul_lt_mul_iff_right₀ (by positivity : 0 < R^2),dist_eq_norm,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos hR,mul_lt_mul_iff_right₀ hR,← dist_eq_norm]
  rfl

lemma dil_restrict (hR : 0 < R) (U : Set (Point n)) :
    (measureOn (dilation n hR ⁻¹' U)).map (dilation n hR) = jac n R • measureOn U := by
  unfold measureOn
  rw [← (dil_emb hR).restrict_map]
  change ((volume : Measure (Point n)).map _).restrict U = _
  rw [dil_map,Measure.restrict_smul]
  rfl

lemma dil_ae (hR : 0 < R) (U : Set (Point n)) (p : Point n → Prop) :
    (∀ᵐ z ∂measureOn (dilation n hR ⁻¹' U), p (dilation n hR z)) ↔ ∀ᵐ z ∂measureOn U, p z := by
  rw [← (dil_emb hR).ae_map_iff, dil_restrict, Measure.ae_ennreal_smul_measure_iff]
  unfold jac
  positivity

lemma dil_l2 (hR : 0 < R) (U : Set (Point n)) (u : Scalar n) :
    eLpNorm (u ∘ dilation n hR) 2 (measureOn (dilation n hR ⁻¹' U)) =
    ENNReal.ofReal (R ^ (-((n : ℝ)+2)/2)) * eLpNorm u 2 (measureOn U) := by
  rw [← (dil_emb hR).eLpNorm_map_measure,dil_restrict,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num)]
  simp only [jac,one_div, ENNReal.toReal_inv,ENNReal.toReal_ofNat,smul_eq_mul]
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul hR.le,← Real.rpow_neg hR.le]
  push_cast
  ring_nf

variable {U : Set (Point n)}

lemma dil_int (hR : 0 < R) (f : Scalar n) :
    (∫ z, f (dilation n hR z) ∂measureOn (dilation n hR ⁻¹' U)) =
      (jac n R).toReal * ∫ z, f z ∂measureOn U := by
  rw [← (dil_emb hR).integral_map f,dil_restrict,integral_smul_measure,smul_eq_mul]

lemma dil_meas (hR : 0 < R) {E : Type} [TopologicalSpace E] {f : Point n → E}
    (hf : AEStronglyMeasurable f (measureOn U)) :
    AEStronglyMeasurable (f ∘ dilation n hR) (measureOn (dilation n hR ⁻¹' U)) := by
  apply (dil_emb hR).aestronglyMeasurable_map_iff.mp
  rw [dil_restrict]
  exact hf.smul_measure _

lemma dil_mem (hR : 0 < R) {E : Type} [NormedAddCommGroup E] {f : Point n → E}
    (hf : MemLp f 2 (measureOn U)) :
    MemLp (f ∘ dilation n hR) 2 (measureOn (dilation n hR ⁻¹' U)) := by
  apply MemLp.comp_of_map _ (dil_emb hR).measurable.aemeasurable
  rw [dil_restrict]
  exact hf.smul_measure ENNReal.ofReal_ne_top

lemma dil_test (hR : 0 < R) {φ : Scalar n} (hφ : Test (dilation n hR ⁻¹' U) φ) :
    Test U (φ ∘ (dilation n hR).symm) := by
  refine ⟨hφ.1.comp (dilation n hR).symm.contDiff,
    hφ.2.1.comp_homeomorph (dilation n hR).symm.toHomeomorph,?_⟩
  intro z hz
  have h := (Set.ext_iff.mp (tsupport_comp_eq_preimage φ
    (dilation n hR).symm.toHomeomorph) z).mp hz
  have he : dilation n hR ((dilation n hR).symm z) ∈ U := hφ.2.2 h
  simpa using he

lemma dil_deriv (hR : 0 < R) {φ : Scalar n} (hφ : Test (dilation n hR ⁻¹' U) φ)
    (z v : Point n) :
    fderiv ℝ φ z v = fderiv ℝ (φ ∘ (dilation n hR).symm) (dilation n hR z)
      (dilation n hR v) := by
  let T := dilation n hR
  let ψ := φ ∘ T.symm
  have he : φ = ψ ∘ T := by ext; simp [ψ]
  have hψ : Differentiable ℝ ψ := (dil_test hR hφ).1.differentiable (by simp)
  conv_lhs => rw [he,fderiv_comp z (hψ _) (T.differentiable z),T.fderiv]
  rfl

lemma dil_space (hR : 0 < R) {φ : Scalar n} (hφ : Test (dilation n hR ⁻¹' U) φ)
    (z : Point n) (v : Space n) :
    fderiv ℝ φ z (0,v) = R * fderiv ℝ (φ ∘ (dilation n hR).symm) (dilation n hR z) (0,v) := by
  rw [dil_deriv hR hφ, show dilation n hR (0,v) = R • ((0,v) : Point n) by
    simp [dilation,Prod.smul_mk], map_smul,smul_eq_mul]

lemma dil_time (hR : 0 < R) {φ : Scalar n} (hφ : Test (dilation n hR ⁻¹' U) φ)
    (z : Point n) :
    fderiv ℝ φ z (1,0) = R^2 * fderiv ℝ (φ ∘ (dilation n hR).symm) (dilation n hR z) (1,0) := by
  rw [dil_deriv hR hφ, show dilation n hR (1,0) = R^2 • ((1,0) : Point n) by
    simp [dilation,Prod.smul_mk], map_smul,smul_eq_mul]

open scoped InnerProductSpace

lemma dil_local (hR : 0 < R) {u : Scalar n} {g : Field n} (hg : LocalEnergy U u g) :
    LocalEnergy (dilation n hR ⁻¹' U) (u ∘ dilation n hR) (R • (g ∘ dilation n hR)) := by
  let T := dilation n hR
  refine ⟨dil_meas hR hg.1,(dil_meas hR hg.2.1).const_smul R,?_,?_⟩
  · intro K hs hk
    obtain ⟨h1,h2⟩ := localL2 hg (show T '' K ⊆ U from image_subset_iff.mpr hs)
      (hk.image T.continuous)
    have hu := dil_mem hR h1
    have hv := dil_mem hR h2
    rw [show dilation n hR ⁻¹' (T '' K) = K from preimage_image_eq _ T.injective] at hu hv
    rw [energyNorm,ENNReal.rpow_lt_top_iff_of_pos (by norm_num),ENNReal.add_lt_top,
      ENNReal.pow_lt_top_iff, ENNReal.pow_lt_top_iff]
    exact ⟨Or.inl hu,Or.inl (hv.const_smul R)⟩
  intro φ hp v
  let ψ := φ ∘ T.symm
  have he (z : Point n) : φ z = ψ (T z) := by simp [ψ]
  have h1 := dil_int (U := U) hR (fun z => ⟪g z,v⟫_ℝ * ψ z)
  have h2 := dil_int (U := U) hR (fun z => u z * fderiv ℝ ψ z (0,v))
  change (∫ z, ⟪R • g (T z), v⟫_ℝ * φ z ∂measureOn (T ⁻¹' U)) =
    -(∫ z, u (T z) * fderiv ℝ φ z (0,v) ∂measureOn (T ⁻¹' U))
  simp_rw [real_inner_smul_left,mul_assoc,he,dil_space hR hp,
    mul_left_comm (u _) R]
  rw [integral_const_mul,integral_const_mul,h1,h2,hg.2.2.2 ψ (dil_test hR hp)]
  ring

lemma dil_sub (hR : 0 < R) {l L d D : ℝ} {A : Diffusion n} {B : Field n}
    {u : Scalar n} (hd : R*d ≤ D) (hu : Subsolution U l L d A B u) :
    Subsolution (dilation n hR ⁻¹' U) l L D (A ∘ dilation n hR)
      (R • (B ∘ dilation n hR)) (u ∘ dilation n hR) := by
  let T := dilation n hR
  obtain ⟨⟨hl,hL,hD,hA,hB,hAB⟩,g,hg,hs⟩ := hu
  refine ⟨⟨hl,hL,(mul_nonneg hR.le hD).trans hd,dil_meas hR hA,
    (dil_meas hR hB).const_smul R,?_⟩,_,dil_local hR hg,?_⟩
  · filter_upwards [(dil_ae hR U _).mpr hAB] with z hz
    refine ⟨?_,hz.2⟩
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hR]
    exact (mul_le_mul_of_nonneg_left hz.1 hR.le).trans hd
  intro φ hp hn
  let ψ := φ ∘ T.symm
  have he (z : Point n) : φ z = ψ (T z) := by simp [ψ]
  have h := hs ψ (dil_test hR hp) (fun z => hn _)
  let f : Scalar n := fun z => -u z * fderiv ℝ ψ z (1,0) +
    fderiv ℝ ψ z (0,A z (g z)) - (⟪B z,g z⟫_ℝ + 0) * ψ z
  have h0 : (∫ z, f z ∂measureOn U) ≤ 0 := h
  have hi : (∫ z, R^2 * f (T z) ∂measureOn (T ⁻¹' U)) ≤ 0 := by
    rw [integral_const_mul,dil_int hR f]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg h0)
  refine le_trans (le_of_eq ?_) hi
  unfold WeakCylinders.residual
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pi.smul_apply,Function.comp_apply, Pi.zero_apply,map_smul,real_inner_smul_left,
    real_inner_smul_right,dil_space hR hp,dil_time hR hp,he,f]
  rw [show ((0,R • A (T z) (g (T z))) : Point n) = R • ((0,A (T z) (g (T z))) : Point n)
    by simp [Prod.smul_mk], map_smul,smul_eq_mul]
  dsimp [ψ,T]
  ring

theorem half_of_unit (hs : UnitBound) : HalfBound := by
  intro n l L D hl hL hD
  obtain ⟨C,hC,h⟩ := hs n l L D hl hL hD
  refine ⟨C,hC,?_⟩
  intro c A B u R d hR hd hu hn
  let T := dilation n hR
  let a := T.symm c
  have he (r : ℝ) : dilation n hR ⁻¹' Q (R*r) c = Q r a := by
    simpa [a,T] using dil_preimage hR a r
  have h1 : dilation n hR ⁻¹' Q R c = Q 1 a := by simpa using he 1
  have h2 : dilation n hR ⁻¹' Q (R/2) c = Q (1/2) a := by simpa [div_eq_mul_inv] using he (1/2)
  have hsub := dil_sub hR hd hu
  have hn' := (dil_ae hR _ _).mpr hn
  have heq := dil_l2 hR (Q R c) u
  rw [h1] at hsub hn' heq
  apply (dil_ae hR _ _).mp
  rw [h2, ENNReal.ofReal_mul hC.le,mul_assoc,← heq]
  exact h hsub hn'

end Scaling
theorem scaled_of_smallNorm (hs : Specs.IndexGeometry.GEO12.SmallNorm.smallNorm) :
    Specs.IndexGeometry.GEO12.SmallNorm.scaled :=
  scaled_of_half (half_of_unit (unit_of_smallNorm hs))


section SmoothSpatial
open scoped NNReal
variable {m : ℕ}

def tensor (f : Space n → ℝ) (g : Space m → ℝ) : Space n × Space m → ℝ :=
  fun z => f z.1 * g z.2

lemma tensor_norm {f : Space n → ℝ} {g : Space m → ℝ}
    (hf : Continuous f) (hg : Continuous g) {p : ℝ≥0∞} (hp : p ≠ 0) (ht : p ≠ ⊤) :
    eLpNorm (tensor f g) p volume = eLpNorm f p volume * eLpNorm g p volume := by
  have h : Continuous (tensor f g) := (hf.comp continuous_fst).mul (hg.comp continuous_snd)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht h.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht hf.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht hg.aestronglyMeasurable,Measure.volume_eq_prod]
  simp only [tensor,enorm_mul,ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
  rw [lintegral_prod_mul (hf.aestronglyMeasurable.enorm.pow_const _)
      (hg.aestronglyMeasurable.enorm.pow_const _), ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

lemma tensor_deriv {f : Space n → ℝ} {g : Space m → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    eLpNorm (fderiv ℝ (tensor f g)) 2 volume ≤
      eLpNorm f 2 volume * eLpNorm (fderiv ℝ g) 2 volume +
      eLpNorm (fderiv ℝ f) 2 volume * eLpNorm g 2 volume := by
  let F := tensor (fun x => ‖f x‖) (fun y => ‖fderiv ℝ g y‖)
  let G := tensor (fun x => ‖fderiv ℝ f x‖) (fun y => ‖g y‖)
  have h : ContDiff ℝ 1 (tensor f g) := (hf.comp contDiff_fst).mul (hg.comp contDiff_snd)
  refine le_trans (b := eLpNorm (F+G) 2 volume) (eLpNorm_mono
    (h.continuous_fderiv (by simp)).aestronglyMeasurable ?_) ?_
  · intro z
    rw [Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    change ‖fderiv ℝ ((f ∘ Prod.fst) * (g ∘ Prod.snd)) z‖ ≤ _
    have h1 := hf.differentiable (by simp)
    have h2 := hg.differentiable (by simp)
    rw [fderiv_mul ((h1.comp differentiable_fst) z) ((h2.comp differentiable_snd) z),
      fderiv_comp z (h1 _) differentiableAt_fst, fderiv_comp z (h2 _) differentiableAt_snd,
      fderiv_fst, fderiv_snd]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _))) (norm_nonneg _)
    · rw [norm_smul]
      change _ ≤ ‖fderiv ℝ f z.1‖ * ‖g z.2‖
      rw [mul_comm _ ‖g z.2‖]
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))) (norm_nonneg _)
  · refine (eLpNorm_add_le (by norm_num)).trans (le_of_eq ?_)
    unfold F G
    rw [tensor_norm hf.continuous.norm (hg.continuous_fderiv (by simp)).norm (by norm_num) (by norm_num),
      tensor_norm (hf.continuous_fderiv (by simp)).norm hg.continuous.norm (by norm_num) (by norm_num)]
    rw [eLpNorm_norm _ hf.continuous.aestronglyMeasurable, eLpNorm_norm _ (hg.continuous_fderiv (by simp)).aestronglyMeasurable, eLpNorm_norm _ (hf.continuous_fderiv (by simp)).aestronglyMeasurable, eLpNorm_norm _ hg.continuous.aestronglyMeasurable]

lemma tensor_compact {f : Space n → ℝ} {g : Space m → ℝ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) : HasCompactSupport (tensor f g) := by
  apply HasCompactSupport.of_support_subset_isCompact (hf.prod hg)
  intro z hz
  change f z.1 * g z.2 ≠ 0 at hz
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz),subset_tsupport _ (right_ne_zero_of_mul hz)⟩

def auxBump (m : ℕ) : ContDiffBump (0 : Space m) := ⟨1,2,by norm_num,by norm_num⟩

lemma tensor_constant {a b c d : ℝ≥0∞} (ha : a ≠ 0) (ha' : a ≠ ⊤)
    (hb : b ≠ ⊤) (hc : c ≠ ⊤) (hd : d ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y z : ℝ≥0∞, x * a ≤ b * (y * c + z * d) →
      x ≤ ENNReal.ofReal C * (z + y) := by
  let k := b * (c + d) * a⁻¹
  have hk : k ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hb
    (ENNReal.add_ne_top.mpr ⟨hc,hd⟩)) (ENNReal.inv_ne_top.mpr ha)
  refine ⟨k.toReal + 1,by positivity,?_⟩
  intro x y z h
  have hk' : k ≤ ENNReal.ofReal (k.toReal + 1) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num),ENNReal.ofReal_toReal hk]
    exact le_self_add
  refine le_trans ?_ (mul_le_mul_left hk' _)
  apply (ENNReal.mul_le_mul_iff_left ha ha').mp
  refine h.trans ?_
  calc
    _ ≤ b * ((z+y)*c + (z+y)*d) :=
      mul_le_mul_right (add_le_add (mul_le_mul_left le_add_self _) (mul_le_mul_left le_self_add _)) _
    _ = k * (z+y) * a := by
      unfold k
      rw [← mul_add,mul_right_comm _ (z+y), mul_assoc _ a⁻¹, ENNReal.inv_mul_cancel ha ha',
        mul_one,mul_comm (z+y),mul_assoc]

lemma spatialPower_pos (n : ℕ) : 0 < spatialPower n := by
  have hd := dim_gt n
  exact div_pos (by linarith) (by linarith)

theorem smooth_spatial (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Space n → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      eLpNorm f (ENNReal.ofReal (2 * spatialPower n)) volume ≤
        ENNReal.ofReal C * (eLpNorm (fderiv ℝ f) 2 volume + eLpNorm f 2 volume) := by
  let m := 3 - n
  let μ := (volume : Measure (Space n)).prod (volume : Measure (Space m))
  let g : Space m → ℝ := auxBump m
  have hg : ContDiff ℝ 1 g := (auxBump m).contDiff
  have hgc : HasCompactSupport g := (auxBump m).hasCompactSupport
  let q := (2 * spatialPower n).toNNReal
  have hq : (q : ℝ) = 2 * spatialPower n := Real.coe_toNNReal _ (by have := spatialPower_pos n; positivity)
  have hq' : (q : ℝ≥0∞) ≠ 0 := by
    have hx : 0 < (q : ℝ) := by rw [hq]; have := spatialPower_pos n; positivity
    exact (ENNReal.coe_pos.mpr (NNReal.coe_pos.mp hx)).ne'
  have hne : eLpNorm g q volume ≠ 0 := by
    intro h
    have he := (hg.continuous.ae_eq_iff_eq volume continuous_zero).mp ((eLpNorm_eq_zero_iff hq').mp h)
    have h1 : g 0 = 1 := (auxBump m).one_of_mem_closedBall
      (Metric.mem_closedBall_self (auxBump m).rIn_pos.le)
    simp [he] at h1
  have hfin : Module.finrank ℝ (Space n × Space m) = max n 3 := by
    rw [Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
    unfold m
    omega
  have hd : 0 < Module.finrank ℝ (Space n × Space m) := by omega
  have hexp : (q : ℝ)⁻¹ = ((2 : ℝ≥0) : ℝ)⁻¹ - (Module.finrank ℝ (Space n × Space m) : ℝ)⁻¹ := by
    rw [hq,hfin,Nat.cast_max,Nat.cast_ofNat,NNReal.coe_ofNat]
    change (2 * (dimension n / (dimension n - 2)))⁻¹ = (2 : ℝ)⁻¹ - (dimension n)⁻¹
    have hD : 0 < dimension n := by linarith [dim_gt n]
    rw [mul_inv,inv_div]
    field_simp
  let S := eLpNormLESNormFDerivOfEqInnerConst μ ((2 : ℝ≥0) : ℝ)
  obtain ⟨C,hC,h⟩ := tensor_constant hne (hg.continuous.memLp_of_hasCompactSupport hgc).ne
    (ENNReal.coe_ne_top (r := S))
    (show eLpNorm (fderiv ℝ g) 2 volume ≠ ⊤ from
      ((hg.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hgc.fderiv ℝ)).ne)
    (show eLpNorm g 2 volume ≠ ⊤ from (hg.continuous.memLp_of_hasCompactSupport hgc).ne)
  refine ⟨C,hC,?_⟩
  intro f hf hfc
  have ht : ContDiff ℝ 1 (tensor f g) := (hf.comp contDiff_fst).mul (hg.comp contDiff_snd)
  have hi := eLpNorm_le_eLpNorm_fderiv_of_eq_inner μ ht (tensor_compact hfc hgc)
    (by norm_num : (1 : ℝ≥0) ≤ 2) hd hexp
  change eLpNorm f (q : ℝ≥0∞) volume ≤ _
  apply h
  rw [← tensor_norm hf.continuous hg.continuous hq' ENNReal.coe_ne_top]
  rw [ENNReal.coe_ofNat] at hi
  exact hi.trans (mul_le_mul_right (tensor_deriv hf hg) _)

end SmoothSpatial
section Limits

lemma sq_l2 {α E : Type} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {v : α → E} (hv : AEStronglyMeasurable v μ) :
    eLpNorm v 2 μ ^ 2 = ∫⁻ x, ‖v x‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hv
  norm_num at h
  exact h

lemma dominated_norm {μ : Measure (Space n)} {v F : Space n → ℝ} {a : ℕ → Space n → ℝ}
    (hv : AEStronglyMeasurable v μ) (hF : MemLp F 2 μ)
    (ha : ∀ i, Continuous (a i))
    (h : ∀ᵐ x ∂μ, Tendsto (fun i => a i x) atTop (𝓝 (v x)) ∧ ∀ i, ‖a i x‖ ≤ F x) :
    Tendsto (fun i => eLpNorm (a i) 2 μ) atTop (𝓝 (eLpNorm v 2 μ)) := by
  have ht : Tendsto (fun i => eLpNorm (a i) 2 μ ^ 2) atTop (𝓝 (eLpNorm v 2 μ ^ 2)) := by
    simp_rw [sq_l2 hv, fun i => sq_l2 (μ := μ) (ha i).aestronglyMeasurable]
    apply tendsto_lintegral_of_dominated_convergence' (fun x => ‖F x‖ₑ ^ 2)
    · exact fun i => (ha i).aestronglyMeasurable.enorm.pow_const _
    · intro i
      filter_upwards [h] with x hx
      exact pow_le_pow_left₀ zero_le (enorm_le_iff_norm_le.mpr
        ((hx.2 i).trans (le_abs_self _))) 2
    · rw [← sq_l2 hF.aestronglyMeasurable]
      exact ENNReal.pow_ne_top hF.ne
    · filter_upwards [h] with x hx
      simpa only [Function.comp_def,ENNReal.rpow_two] using ((ENNReal.continuous_rpow_const (y := 2)).tendsto _).comp hx.1.enorm
  have he (x : ℝ≥0∞) : (x^2) ^ ((2:ℝ)⁻¹) = x := by
    rw [← ENNReal.rpow_two,ENNReal.rpow_rpow_inv (by norm_num)]
  simpa only [Function.comp_def,he] using
    ((ENNReal.continuous_rpow_const (y := (2:ℝ)⁻¹)).tendsto _).comp ht

lemma bound_limit {μ : Measure (Space n)} {v w F G : Space n → ℝ}
    {a b : ℕ → Space n → ℝ} {C : ℝ} {p : ℝ≥0∞}
    (hv : AEStronglyMeasurable v μ) (hw : AEStronglyMeasurable w μ)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (ha : ∀ i, Continuous (a i)) (hb : ∀ i, Continuous (b i))
    (h1 : ∀ᵐ x ∂μ, Tendsto (fun i => a i x) atTop (𝓝 (v x)) ∧ ∀ i, ‖a i x‖ ≤ F x)
    (h2 : ∀ᵐ x ∂μ, Tendsto (fun i => b i x) atTop (𝓝 (w x)) ∧ ∀ i, ‖b i x‖ ≤ G x)
    (h : ∀ᶠ i in atTop, eLpNorm (a i) p μ ≤
      ENNReal.ofReal C * (eLpNorm (b i) 2 μ + eLpNorm (a i) 2 μ)) :
    eLpNorm v p μ ≤ ENNReal.ofReal C * (eLpNorm w 2 μ + eLpNorm v 2 μ) := by
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun i => (ha i).aestronglyMeasurable) v hv
    (h1.mono fun _ hx => hx.1)).trans ?_
  have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C)
    ((dominated_norm hw hG hb h2).add (dominated_norm hv hF ha h1)) (Or.inr ENNReal.ofReal_ne_top)
  exact (liminf_le_liminf h).trans_eq ht.liminf_eq

lemma square_bound (a b : ℝ≥0∞) : (a+b)^2 ≤ 4 * (a^2 + b^2) := by
  rcases le_total a b with h|h
  · calc
      _ ≤ (b+b)^2 := pow_le_pow_left₀ zero_le (add_le_add_left h _) _
      _ = 4 * b^2 := by ring
      _ ≤ _ := mul_le_mul_right le_add_self _
  · calc
      _ ≤ (a+a)^2 := pow_le_pow_left₀ zero_le (add_le_add_right h _) _
      _ = 4 * a^2 := by ring
      _ ≤ _ := mul_le_mul_right le_self_add _

lemma slice_mem {μ : Measure ℝ} {ν : Measure (Space n)} [SFinite μ] [SFinite ν]
    {F : Scalar n} (hF : MemLp F 2 (μ.prod ν)) :
    ∀ᵐ t ∂μ, MemLp (fun x => F (t,x)) 2 ν := by
  filter_upwards [hF.aestronglyMeasurable.prodMk_left,hF.integrable_sq.prod_right_ae] with t h1 h2
  exact (memLp_two_iff_integrable_sq h1).mpr h2

lemma norm_slice_sq {ν : Measure (Space n)} {v : Space n → ℝ}
    (hv : AEStronglyMeasurable v ν) :
    eLpNorm v (ENNReal.ofReal (2 * spatialPower n)) ν ^ 2 =
    (∫⁻ x, ‖v x‖ₑ ^ (2 * spatialPower n) ∂ν) ^ (1 / spatialPower n) := by
  have h := spatialPower_pos n
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hv,
    ENNReal.toReal_ofReal (by positivity), ← ENNReal.rpow_mul_natCast,Nat.cast_ofNat,
    show 1/(2 * spatialPower n) * 2 = 1 / spatialPower n by field_simp]

lemma integrated {c : Point n} {r C : ℝ} {u : Scalar n} {g : Field n} (hC : 0 < C)
    (hu : LocalEnergy (Q r c) u g)
    (h : ∀ᵐ t ∂volume.restrict (Ioo (c.1-r^2) c.1),
      eLpNorm (fun x => u (t,x)) (ENNReal.ofReal (2 * spatialPower n))
        (volume.restrict (Metric.ball c.2 r)) ≤ ENNReal.ofReal C *
          (eLpNorm (fun x => ‖g (t,x)‖) 2 (volume.restrict (Metric.ball c.2 r)) +
           eLpNorm (fun x => u (t,x)) 2 (volume.restrict (Metric.ball c.2 r)))) :
    mixed r c u ≤ ENNReal.ofReal (C^2*4) *
      (eLpNorm g 2 (measureOn (Q r c)) ^ 2 + mass r c u) := by
  let μ := (volume : Measure ℝ).restrict (Ioo (c.1 - r^2) c.1)
  let ν := (volume : Measure (Space n)).restrict (Metric.ball c.2 r)
  have he : measureOn (Q r c) = μ.prod ν := (Measure.prod_restrict _ _).symm
  have h1 := hu.1
  have h2 := hu.2.1
  rw [mass_eq h1,sq_l2 h1,sq_l2 h2,he] 
  rw [he] at h1 h2
  rw [lintegral_prod _ (h2.enorm.pow_const _), lintegral_prod _ (h1.enorm.pow_const _),
    ← lintegral_add_left' ((h2.enorm.pow_const (2 : ℕ)).lintegral_prod_right'),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [h,h1.prodMk_left,h2.prodMk_left] with t ht hv hw
  rw [← norm_slice_sq hv, ← sq_l2 hv, ← sq_l2 hw, ENNReal.ofReal_mul (sq_nonneg C),
    ENNReal.ofReal_pow hC.le, ENNReal.ofReal_ofNat, mul_assoc]
  rw [eLpNorm_norm _ hw] at ht
  refine (pow_le_pow_left₀ zero_le ht 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_right (square_bound _ _) _

end Limits
section Regularize
open scoped InnerProductSpace
variable {U : Set (Point n)} {ε : ℝ} {u : Scalar n} {g : Field n}

lemma extend_mem (hm : MeasurableSet U) (hu : MemLp u 2 (measureOn U)) :
    MemLp (U.indicator u) 2 volume :=
  (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr hu

lemma extend_avg (hm : MeasurableSet U) (ε : ℝ) (z : Point n) (u : Scalar n) :
    average ε (U.indicator u) z = ∫ y, u y * reflected ε z y ∂measureOn U := by
  rw [average_apply]
  change _ = ∫ y in U, u y * reflected ε z y
  rw [← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : y ∈ U <;> simp [reflected,h,mul_comm]

lemma extend_derivative (hm : MeasurableSet U) (hu : MemLp u 2 (measureOn U))
    (hw : LocalEnergy U u g) (he : 0 < ε) {z : Point n} (hz : Metric.closedBall z ε ⊆ U)
    (v : Space n) :
    fderiv ℝ (average ε (U.indicator u)) z (0,v) =
      ∫ y, ⟪g y,v⟫_ℝ * reflected ε z y ∂measureOn U := by
  rw [average_fderiv (extend_mem hm hu),hw.2.2.2 _ (reflected_test he hz)]
  change _ = -(∫ y in U, u y * fderiv ℝ (reflected ε z) y (0,v))
  rw [← integral_indicator hm,← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : y ∈ U <;> simp [h, reflected_deriv]

lemma deriv_le_average (hm : MeasurableSet U) (hu : MemLp u 2 (measureOn U))
    (hg : MemLp g 2 (measureOn U)) (hw : LocalEnergy U u g) (he : 0 < ε)
    {t : ℝ} {x : Space n} (hz : Metric.closedBall (t,x) ε ⊆ U) :
    ‖fderiv ℝ (fun y => average ε (U.indicator u) (t,y)) x‖ ≤
      ‖average ε (U.indicator (fun z => ‖g z‖)) (t,x)‖ := by
  let φ := reflected ε (t,x)
  have hp := reflected_test he hz
  have hφ : MemLp φ 2 (measureOn U) := by unfold measureOn; exact hp.1.continuous.memLp_of_hasCompactSupport hp.2.1
  have hi := hg.norm.integrable_mul hφ
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have h1 := (average_smooth (extend_mem hm hu) ε).differentiable (by simp) (t,x)
  have h2 := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x)
  change ‖fderiv ℝ (average ε (U.indicator u) ∘ Prod.mk t) x v‖ ≤ _
  rw [(h1.hasFDerivAt.comp x h2).fderiv]
  change ‖fderiv ℝ (average ε (U.indicator u)) (t,x) (0,v)‖ ≤ _
  rw [extend_derivative hm hu hw he hz,extend_avg hm]
  refine le_trans (norm_integral_le_of_norm_le (hi.mul_const ‖v‖) ?_) ?_
  · filter_upwards with y
    have hpos : 0 ≤ φ y := (bump n ε).nonneg_normed _
    rw [norm_mul,Real.norm_eq_abs (reflected _ _ _),abs_of_nonneg hpos]
    exact (mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) hpos).trans_eq
      (mul_right_comm _ _ _)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)

lemma slice_support (hm : MeasurableSet U) {K : Set (Space n)}
    (hK : ∀ᵐ z ∂measureOn U, z.2 ∉ K → u z = 0)
    {δ : ℝ} (he : 0 < ε) (hδ : ε ≤ δ) (t : ℝ) :
    tsupport (fun x => average ε (U.indicator u) (t,x)) ⊆ Metric.cthickening δ K := by
  apply closure_minimal _ Metric.isClosed_cthickening
  intro x hx
  by_contra h
  apply hx
  change average ε (U.indicator u) (t,x) = 0
  rw [extend_avg hm]
  apply integral_eq_zero_of_ae
  filter_upwards [hK] with z hz
  by_cases hk : z.2 ∈ K
  · by_cases hp : reflected ε (t,x) z = 0
    · exact mul_eq_zero_of_right _ hp
    have hd := reflected_support he (t,x) (subset_tsupport _ hp)
    rw [Metric.mem_closedBall,Prod.dist_eq] at hd
    have hd' : dist z.2 x ≤ δ := (le_max_right _ _).trans (hd.trans hδ)
    exact (h (Metric.closedBall_subset_cthickening hk δ
      (Metric.mem_closedBall.mpr (by rwa [dist_comm])))).elim
  · exact mul_eq_zero_of_left (hz hk) _

lemma supported_norm {E : Type} [NormedAddCommGroup E] {f : Space n → E}
    {V : Set (Space n)} (hm : MeasurableSet V) (hs : tsupport f ⊆ V) :
    eLpNorm f 2 volume = eLpNorm f 2 (volume.restrict V) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet]
  congr 1
  ext x
  by_cases hx : x ∈ V
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)]

def SmoothBound (n : ℕ) (C : ℝ) : Prop :=
  ∀ f : Space n → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
    eLpNorm f (ENNReal.ofReal (2 * spatialPower n)) volume ≤
      ENNReal.ofReal C * (eLpNorm (fderiv ℝ f) 2 volume + eLpNorm f 2 volume)

lemma derivative_comparison {E : Type} [NormedAddCommGroup E]
    {V W : Set (Space n)} (hsub : V ⊆ W) (hm : MeasurableSet W)
    {D : Space n → E} {b : Space n → ℝ} (hc : Continuous D) (ht : tsupport D ⊆ V)
    (hb : ∀ x ∈ V, ‖D x‖ ≤ ‖b x‖) :
    eLpNorm D 2 volume ≤ eLpNorm b 2 (volume.restrict W) := by
  rw [supported_norm hm (ht.trans hsub)]
  apply eLpNorm_mono hc.aestronglyMeasurable
  intro x
  by_cases hx : x ∈ V
  · exact hb x hx
  · rw [image_eq_zero_of_notMem_tsupport (mt (@ht x) hx),norm_zero]
    exact norm_nonneg _

lemma compare_norms {E : Type} [NormedAddCommGroup E] {W : Set (Space n)}
    {f b : Space n → ℝ} {D : Space n → E} {p C : ℝ≥0∞}
    (h : eLpNorm f p volume ≤ C * (eLpNorm D 2 volume + eLpNorm f 2 volume))
    (hd : eLpNorm D 2 volume ≤ eLpNorm b 2 (volume.restrict W))
    (hf : eLpNorm f 2 volume = eLpNorm f 2 (volume.restrict W)) :
    eLpNorm f p (volume.restrict W) ≤
      C * (eLpNorm b 2 (volume.restrict W) + eLpNorm f 2 (volume.restrict W)) :=
  (eLpNorm_mono_measure f Measure.restrict_le_self).trans
    (h.trans (mul_le_mul_right (add_le_add hd hf.le) _))

lemma restrict_smooth_estimate {C : ℝ} (hs : SmoothBound n C)
    {V W : Set (Space n)} (hV : IsCompact V) (hsub : V ⊆ W) (hm : MeasurableSet W)
    {f b : Space n → ℝ} (hf : ContDiff ℝ 1 f) (hfs : tsupport f ⊆ V)
    (hb : ∀ x ∈ V, ‖fderiv ℝ f x‖ ≤ ‖b x‖) :
    eLpNorm f (ENNReal.ofReal (2 * spatialPower n)) (volume.restrict W) ≤
      ENNReal.ofReal C * (eLpNorm b 2 (volume.restrict W) + eLpNorm f 2 (volume.restrict W)) := by
  have hfc : HasCompactSupport f := hV.of_isClosed_subset (isClosed_tsupport _) hfs
  have hi := hs f hf hfc
  have hd : eLpNorm (fderiv ℝ f) 2 volume ≤ eLpNorm b 2 (volume.restrict W) :=
    derivative_comparison hsub hm (hf.continuous_fderiv (by simp))
      ((tsupport_fderiv_subset ℝ).trans hfs) hb
  exact compare_norms hi hd (supported_norm hm (hfs.trans hsub))

lemma regularized_slice {C : ℝ} (hs : SmoothBound n C)
    {R : ℝ} {c : Point n} (hu : MemLp u 2 (measureOn (Q R c)))
    (hg : MemLp g 2 (measureOn (Q R c))) (hw : LocalEnergy (Q R c) u g)
    {K : Set (Space n)} (hk : K ⊆ Metric.ball c.2 R) (hkc : IsCompact K)
    (hK : ∀ᵐ z ∂measureOn (Q R c), z.2 ∉ K → u z = 0)
    {t : ℝ} (ht : t ∈ Ioo (c.1-R^2) c.1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      eLpNorm (fun x => average ε ((Q R c).indicator u) (t,x))
        (ENNReal.ofReal (2 * spatialPower n)) (volume.restrict (Metric.ball c.2 R)) ≤
      ENNReal.ofReal C * (eLpNorm (fun x => average ε ((Q R c).indicator
        (fun z => ‖g z‖)) (t,x)) 2 (volume.restrict (Metric.ball c.2 R)) +
        eLpNorm (fun x => average ε ((Q R c).indicator u) (t,x))
          2 (volume.restrict (Metric.ball c.2 R))) := by
  have ho : IsOpen (Q R c) := isOpen_Ioo.prod Metric.isOpen_ball
  obtain ⟨δ,hδ,hV⟩ := hkc.exists_cthickening_subset_open Metric.isOpen_ball hk
  let V := Metric.cthickening δ K
  have hVc : IsCompact V := hkc.cthickening
  have hsub : {t} ×ˢ V ⊆ Q R c := prod_mono (singleton_subset_iff.mpr ht) hV
  obtain ⟨d,hd,hW⟩ := (isCompact_singleton.prod hVc).exists_cthickening_subset_open ho hsub
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with ε he heδ hed
  let f := fun x => average ε ((Q R c).indicator u) (t,x)
  have hf : ContDiff ℝ 1 f := ((average_smooth (extend_mem ho.measurableSet hu) ε).comp
    (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hfs : tsupport f ⊆ V := slice_support ho.measurableSet hK he (le_of_lt heδ) t
  refine restrict_smooth_estimate hs hVc hV Metric.isOpen_ball.measurableSet hf hfs ?_
  intro x hx
  have hclosed : Metric.closedBall (t,x) ε ⊆ Q R c :=
    (Metric.closedBall_subset_closedBall (le_of_lt hed)).trans
      ((Metric.closedBall_subset_cthickening (show (t,x) ∈ {t} ×ˢ V from ⟨rfl,hx⟩) d).trans hW)
  exact deriv_le_average ho.measurableSet hu hg hw he hclosed

def Recovery (U : Set (Point n)) (f : Scalar n) (ε : ℕ → ℝ) :=
  ∃ F : Scalar n, MemLp F 2 (measureOn U) ∧ ∀ᵐ z ∂measureOn U,
    Tendsto (fun i => average (ε i) (U.indicator f) z) atTop (𝓝 (f z)) ∧
    ∀ i, ‖average (ε i) (U.indicator f) z‖ ≤ F z

lemma recovery_of_errors (hm : MeasurableSet U) (hu : MemLp u 2 (measureOn U))
    (e : ℕ → ℝ) (h : ∀ i, eLpNorm (fun z =>
      average (e i) (U.indicator u) z - U.indicator u z) 2 volume ≤ (2⁻¹ : ℝ≥0∞)^i) :
    Recovery U u e := by
  obtain ⟨F,hF,hf⟩ := dominated_L2 (extend_mem hm hu)
    (a := fun i => average (e i) (U.indicator u)) h
  refine ⟨F,hF.restrict U,?_⟩
  change ∀ᵐ z ∂volume.restrict U, _
  filter_upwards [hf.filter_mono (ae_mono Measure.restrict_le_self),ae_restrict_mem hm] with z hz hU
  exact ⟨by simpa only [indicator_of_mem hU] using hz.1,hz.2⟩

lemma recover_pair {v : Scalar n} (hm : MeasurableSet U)
    (hu : MemLp u 2 (measureOn U)) (hv : MemLp v 2 (measureOn U)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝[>] 0) ∧ Recovery U u e ∧ Recovery U v e := by
  have h (i : ℕ) : ∃ r : ℝ, r ∈ Ioo 0 (1 / ((i : ℝ)+1)) ∧
      eLpNorm (fun z => average r (U.indicator u) z - U.indicator u z) 2 volume ≤ (2⁻¹ : ℝ≥0∞)^i ∧
      eLpNorm (fun z => average r (U.indicator v) z - U.indicator v z) 2 volume ≤ (2⁻¹ : ℝ≥0∞)^i := by
    have hp : 0 < (2⁻¹ : ℝ≥0∞)^i := ENNReal.pow_pos (by norm_num : (0:ℝ≥0∞) < 2⁻¹) i
    have hb : 0 < 1 / ((i : ℝ)+1) := by positivity
    have hmem : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
    exact ((Eventually.and hmem (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb))).and
      ((((average_limit (extend_mem hm hu)).eventually (gt_mem_nhds hp)).mono fun _ h => h.le).and
       (((average_limit (extend_mem hm hv)).eventually (gt_mem_nhds hp)).mono fun _ h => h.le))).exists
  choose e he using h
  refine ⟨e,?_,recovery_of_errors hm hu e (fun i => (he i).2.1),
    recovery_of_errors hm hv e (fun i => (he i).2.2)⟩
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i => (he i).1.1.le) (fun i => (he i).1.2.le)
  · exact Eventually.of_forall fun i => (he i).1.1

lemma weak_slices {R : ℝ} {c : Point n} {C : ℝ} (hs : SmoothBound n C)
    (hu : MemLp u 2 (measureOn (Q R c)))
    (hg : MemLp g 2 (measureOn (Q R c))) (hw : LocalEnergy (Q R c) u g)
    {K : Set (Space n)} (hk : K ⊆ Metric.ball c.2 R) (hkc : IsCompact K)
    (hK : ∀ᵐ z ∂measureOn (Q R c), z.2 ∉ K → u z = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo (c.1-R^2) c.1),
      eLpNorm (fun x => u (t,x)) (ENNReal.ofReal (2 * spatialPower n))
        (volume.restrict (Metric.ball c.2 R)) ≤ ENNReal.ofReal C *
          (eLpNorm (fun x => ‖g (t,x)‖) 2 (volume.restrict (Metric.ball c.2 R)) +
           eLpNorm (fun x => u (t,x)) 2 (volume.restrict (Metric.ball c.2 R))) := by
  let μ := (volume : Measure ℝ).restrict (Ioo (c.1 - R^2) c.1)
  let ν := (volume : Measure (Space n)).restrict (Metric.ball c.2 R)
  have he : measureOn (Q R c) = μ.prod ν := (Measure.prod_restrict _ _).symm
  have hm : MeasurableSet (Q R c) := (isOpen_Ioo.prod Metric.isOpen_ball).measurableSet
  obtain ⟨e,he',⟨F,hF,hf⟩,G,hG,hg'⟩ := recover_pair hm hu hg.norm
  have hu' := hw.1
  have hv := hw.2.1.norm
  rw [he] at hF hG hf hg' hu' hv
  filter_upwards [ae_restrict_mem measurableSet_Ioo, slice_mem hF, slice_mem hG,
    Measure.ae_ae_of_ae_prod hf,Measure.ae_ae_of_ae_prod hg',hu'.prodMk_left,hv.prodMk_left]
    with t ht h1 h2 h3 h4 h5 h6
  have hlim := he'.eventually (regularized_slice hs hu hg hw hk hkc hK ht)
  exact bound_limit (a := fun i x => average (e i) ((Q R c).indicator u) (t,x))
    (b := fun i x => average (e i) ((Q R c).indicator (fun z => ‖g z‖)) (t,x))
    h5 h6 h1 h2
    (fun i => (average_smooth (extend_mem hm hu) _).continuous.comp (continuous_const.prodMk continuous_id))
    (fun i => (average_smooth (extend_mem hm hg.norm) _).continuous.comp (continuous_const.prodMk continuous_id))
    h3 h4 hlim

end Regularize

theorem spatial : SpatialEstimate := by
  intro n
  obtain ⟨C,hC,h⟩ := smooth_spatial n
  refine ⟨C^2 * 4, by positivity,?_⟩
  intro R c u g _ hw hK
  obtain ⟨K,hk,hkc,hs⟩ := hK
  by_cases htop : eLpNorm g 2 (measureOn (Q R c)) ^ 2 + mass R c u = ⊤
  · rw [htop,ENNReal.mul_top (by positivity)]
    exact le_top
  have hl := lt_top_iff_ne_top.mpr htop
  rw [mass_eq hw.1, ENNReal.add_lt_top,ENNReal.pow_lt_top_iff,ENNReal.pow_lt_top_iff] at hl
  have hu : MemLp u 2 (measureOn (Q R c)) := hl.2.resolve_right (by decide)
  have hg : MemLp g 2 (measureOn (Q R c)) := hl.1.resolve_right (by decide)
  exact integrated hC hw (weak_slices h hu hg hw hk hkc hs)

theorem parabolic : Specs.IndexGeometry.GEO12.SmallNorm.parabolic :=
  parabolic_of_spatial spatial

theorem iteration : Specs.IndexGeometry.GEO12.SmallNorm.iteration :=
  iteration_of_parabolic parabolic cutoffs

theorem smallNorm : Specs.IndexGeometry.GEO12.SmallNorm.smallNorm :=
  smallNorm_of_iteration iteration

theorem scaled : Specs.IndexGeometry.GEO12.SmallNorm.scaled :=
  scaled_of_smallNorm smallNorm

end IndexGeometry.GEO12.SmallNorm
