import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KModels
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KAngles
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

noncomputable section

open Set
open scoped ENNReal

namespace Geo05.KAngles

open Geo05.KModels

private theorem D_of_pos {k : ℝ} (hk : 0 < k) :
    D k = ENNReal.ofReal (Real.pi / Real.sqrt k) := ite_eq_left hk

private theorem D_of_nonpos {k : ℝ} (hk : k ≤ 0) : D k = ⊤ :=
  ite_eq_right (not_lt.mpr hk)

private theorem D_toReal_of_pos {k : ℝ} (hk : 0 < k) :
    (D k).toReal = Real.pi / Real.sqrt k := by
  rw [D_of_pos hk, ENNReal.toReal_ofReal (div_nonneg Real.pi_pos.le (Real.sqrt_nonneg k))]

private theorem lt_D_iff {k a : ℝ} (hk : 0 < k) :
    ENNReal.ofReal a < D k ↔ a < Real.pi / Real.sqrt k := by
  rw [D_of_pos hk, ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos (Real.sqrt_pos.2 hk))]

private theorem scaled_lt_pi {k a : ℝ} (hk : 0 < k) (ha : ENNReal.ofReal a < D k) :
    Real.sqrt k * a < Real.pi := by
  rw [mul_comm]
  exact (lt_div_iff₀ (Real.sqrt_pos.2 hk)).mp ((lt_D_iff hk).mp ha)

private def flatArgument (a b θ : ℝ) : ℝ :=
  a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ

private def sphericalArgument (a b θ : ℝ) : ℝ :=
  Real.cos a * Real.cos b + Real.sin a * Real.sin b * Real.cos θ

private def hyperbolicArgument (a b θ : ℝ) : ℝ :=
  Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b * Real.cos θ

private theorem oppositeLength_zero (a b θ : ℝ) :
    oppositeLength 0 a b θ = Real.sqrt (flatArgument a b θ) := by
  simp [oppositeLength, Specs.Geo05.KModels.oppositeLengthValue, flatArgument]

private theorem oppositeLength_pos {k : ℝ} (hk : 0 < k) (a b θ : ℝ) :
    oppositeLength k a b θ =
      Real.arccos (sphericalArgument (Real.sqrt k * a) (Real.sqrt k * b) θ) /
        Real.sqrt k := by
  simp [oppositeLength, Specs.Geo05.KModels.oppositeLengthValue, hk, ne_of_gt hk,
    sphericalArgument]

private theorem oppositeLength_neg {k : ℝ} (hk : k < 0) (a b θ : ℝ) :
    oppositeLength k a b θ =
      Real.arcosh (hyperbolicArgument (Real.sqrt (-k) * a) (Real.sqrt (-k) * b) θ) /
        Real.sqrt (-k) := by
  simp [oppositeLength, Specs.Geo05.KModels.oppositeLengthValue,
    ne_of_lt hk, not_lt.mpr hk.le, hyperbolicArgument]

private theorem flatArgument_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (θ : ℝ) :
    0 ≤ flatArgument a b θ := by
  have h := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg ha hb))
    (sub_nonneg.mpr (Real.cos_le_one θ))
  calc
    0 ≤ (a - b) ^ 2 + 2 * (a * b) * (1 - Real.cos θ) := add_nonneg (sq_nonneg _) h
    _ = flatArgument a b θ := by unfold flatArgument; ring

private theorem sphericalArgument_mem {a b : ℝ} (hs : 0 ≤ Real.sin a * Real.sin b)
    (θ : ℝ) : sphericalArgument a b θ ∈ Icc (-1) 1 := by
  have hl := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) hs
  have hu := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hs
  unfold sphericalArgument
  constructor
  · linarith [Real.cos_add a b, Real.neg_one_le_cos (a + b)]
  · linarith [Real.cos_sub a b, Real.cos_le_one (a - b)]

private theorem hyperbolicArgument_one_le {a b : ℝ} (hs : 0 ≤ Real.sinh a * Real.sinh b)
    (θ : ℝ) : 1 ≤ hyperbolicArgument a b θ := by
  have hu := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hs
  unfold hyperbolicArgument
  linarith [Real.cosh_sub a b, Real.one_le_cosh (a - b)]

private theorem sphericalSin_pos {k a : ℝ} (hk : 0 < k) (ha : 0 < a)
    (haD : ENNReal.ofReal a < D k) : 0 < Real.sin (Real.sqrt k * a) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos (Real.sqrt_pos.2 hk) ha) (scaled_lt_pi hk haD)

private theorem hyperbolicSinh_pos {k a : ℝ} (hk : k < 0) (ha : 0 < a) :
    0 < Real.sinh (Real.sqrt (-k) * a) :=
  Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.2 (neg_pos.mpr hk)) ha)

theorem oppositeLengthStrictMono {k a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haD : ENNReal.ofReal a < D k) (hbD : ENNReal.ofReal b < D k) :
    StrictMonoOn (oppositeLength k a b) (Icc 0 Real.pi) := by
  intro θ hθ φ hφ hlt
  have hcos := Real.strictAntiOn_cos hθ hφ hlt
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hs := mul_pos (hyperbolicSinh_pos hk ha) (hyperbolicSinh_pos hk hb)
    rw [oppositeLength_neg hk, oppositeLength_neg hk]
    refine div_lt_div_of_pos_right (Real.strictMonoOn_arcosh ?_ ?_ ?_)
      (Real.sqrt_pos.2 (neg_pos.mpr hk))
    · exact zero_lt_one.trans_le (hyperbolicArgument_one_le hs.le θ)
    · exact zero_lt_one.trans_le (hyperbolicArgument_one_le hs.le φ)
    · exact sub_lt_sub_left (mul_lt_mul_of_pos_left hcos hs) _
  · rw [oppositeLength_zero, oppositeLength_zero]
    refine Real.sqrt_lt_sqrt (flatArgument_nonneg ha.le hb.le θ) ?_
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left hcos (by positivity)) _
  · have hs := mul_pos (sphericalSin_pos hk ha haD) (sphericalSin_pos hk hb hbD)
    rw [oppositeLength_pos hk, oppositeLength_pos hk]
    refine div_lt_div_of_pos_right (Real.strictAntiOn_arccos
      (sphericalArgument_mem hs.le φ) (sphericalArgument_mem hs.le θ) ?_)
      (Real.sqrt_pos.2 hk)
    exact add_lt_add_right (mul_lt_mul_of_pos_left hcos hs) _

private theorem arccos_cos_fold {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2 * Real.pi) :
    Real.arccos (Real.cos x) = min x (2 * Real.pi - x) := by
  by_cases h : x ≤ Real.pi
  · rw [min_eq_left (by linarith), Real.arccos_cos hx h]
  · rw [min_eq_right (by linarith), ← Real.cos_two_pi_sub,
      Real.arccos_cos (by linarith) (by linarith)]

theorem oppositeLengthEndpoints {k a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haD : ENNReal.ofReal a < D k) (hbD : ENNReal.ofReal b < D k) :
    oppositeLength k a b 0 = |a - b| ∧
      oppositeLength k a b Real.pi =
        (if 0 < k then min (a + b) (2 * (D k).toReal - a - b) else a + b) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hr := Real.sqrt_pos.2 (neg_pos.mpr hk)
    simp only [oppositeLength_neg hk, hyperbolicArgument, Real.cos_zero, Real.cos_pi,
      mul_one, mul_neg_one, sub_neg_eq_add, not_lt.mpr hk.le, ite_false,
      ← Real.cosh_sub, ← Real.cosh_add, ← mul_sub, ← mul_add]
    rw [← Real.cosh_abs (Real.sqrt (-k) * (a - b)), Real.arcosh_cosh (abs_nonneg _),
      abs_mul, abs_of_pos hr, Real.arcosh_cosh (mul_nonneg hr.le (add_nonneg ha.le hb.le))]
    exact ⟨(div_eq_iff hr.ne').2 (mul_comm _ _), (div_eq_iff hr.ne').2 (mul_comm _ _)⟩
  · simp only [oppositeLength_zero, flatArgument, Real.cos_zero, Real.cos_pi, mul_one,
      mul_neg_one, sub_neg_eq_add, lt_irrefl, ite_false]
    rw [show a ^ 2 + b ^ 2 - 2 * a * b = (a - b) ^ 2 by ring, Real.sqrt_sq_eq_abs,
      show a ^ 2 + b ^ 2 + 2 * a * b = (a + b) ^ 2 by ring,
      Real.sqrt_sq (add_nonneg ha.le hb.le)]
    exact ⟨rfl, rfl⟩
  · have hr := Real.sqrt_pos.2 hk
    have hA := scaled_lt_pi hk haD
    have hB := scaled_lt_pi hk hbD
    have hAn := mul_nonneg hr.le ha.le
    have hBn := mul_nonneg hr.le hb.le
    simp only [oppositeLength_pos hk, sphericalArgument, Real.cos_zero, Real.cos_pi,
      mul_one, mul_neg_one, ← sub_eq_add_neg, ← Real.cos_sub, ← Real.cos_add,
      hk, ite_true, D_toReal_of_pos hk]
    constructor
    · rw [← Real.cos_abs (Real.sqrt k * a - Real.sqrt k * b),
        Real.arccos_cos (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩),
        ← mul_sub, abs_mul, abs_of_pos hr]
      exact (div_eq_iff hr.ne').2 (mul_comm _ _)
    · rw [arccos_cos_fold (add_nonneg hAn hBn) (by linarith)]
      apply (div_eq_iff hr.ne').2
      rw [min_mul_of_nonneg _ _ hr.le]
      congr 1
      · ring
      · field_simp
        ring

private theorem oppositeLength_continuousOn {k a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (oppositeLength k a b) (Icc 0 Real.pi) := by
  change ContinuousOn (fun θ => oppositeLength k a b θ) (Icc 0 Real.pi)
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp only [oppositeLength_neg hk]
    apply ContinuousOn.div_const
    refine Real.continuousOn_arcosh.comp (Continuous.continuousOn ?_) ?_
    · unfold hyperbolicArgument
      fun_prop
    · intro θ _
      exact hyperbolicArgument_one_le
        (mul_pos (hyperbolicSinh_pos hk ha) (hyperbolicSinh_pos hk hb)).le θ
  · simp only [oppositeLength_zero]
    apply Continuous.continuousOn
    unfold flatArgument
    fun_prop
  · simp only [oppositeLength_pos hk]
    apply Continuous.continuousOn
    unfold sphericalArgument
    fun_prop

theorem oppositeLengthRange {k a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haD : ENNReal.ofReal a < D k) (hbD : ENNReal.ofReal b < D k) :
    oppositeLength k a b '' Icc 0 Real.pi =
      Icc |a - b| (if 0 < k then min (a + b) (2 * (D k).toReal - a - b) else a + b) := by
  rw [(oppositeLength_continuousOn ha hb).image_Icc_of_monotoneOn Real.pi_pos.le
    (oppositeLengthStrictMono ha hb haD hbD).monotoneOn,
    (oppositeLengthEndpoints ha hb haD hbD).1, (oppositeLengthEndpoints ha hb haD hbD).2]


theorem sidesLtD {k a b c : ℝ} (h : AdmissibleLengths k a b c) :
    ENNReal.ofReal a < D k ∧ ENNReal.ofReal b < D k ∧ ENNReal.ofReal c < D k := by
  by_cases hk : 0 < k
  · rcases h with ⟨_, _, _, ha, hb, hc, hper⟩
    have hsum := hper hk
    change a + b + c < 2 * (D k).toReal at hsum
    rw [D_toReal_of_pos hk] at hsum
    simp only [lt_D_iff hk]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [D_of_nonpos (not_lt.mp hk)]
    exact ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

private theorem angleCosine_oppositeLength {k a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haD : ENNReal.ofReal a < D k) (hbD : ENNReal.ofReal b < D k) :
    angleCosine k a b (oppositeLength k a b θ) = Real.cos θ := by
  change Specs.Geo05.KModels.angleCosineValue k a b (oppositeLength k a b θ) = _
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hr := Real.sqrt_pos.2 (neg_pos.mpr hk)
    have hs := mul_pos (hyperbolicSinh_pos hk ha) (hyperbolicSinh_pos hk hb)
    simp only [Specs.Geo05.KModels.angleCosineValue, ne_of_lt hk, not_lt.mpr hk.le, ite_false,
      oppositeLength_neg hk]
    have hscale (x : ℝ) : Real.sqrt (-k) * (x / Real.sqrt (-k)) = x := by
      rw [mul_comm, div_mul_cancel₀ _ hr.ne']
    rw [hscale, Real.cosh_arcosh (hyperbolicArgument_one_le hs.le θ)]
    apply (div_eq_iff hs.ne').2
    unfold hyperbolicArgument
    ring
  · simp only [Specs.Geo05.KModels.angleCosineValue, ite_true, oppositeLength_zero,
      Real.sq_sqrt (flatArgument_nonneg ha.le hb.le θ)]
    apply (div_eq_iff (by positivity : 2 * a * b ≠ 0)).2
    unfold flatArgument
    ring
  · have hr := Real.sqrt_pos.2 hk
    have hs := mul_pos (sphericalSin_pos hk ha haD) (sphericalSin_pos hk hb hbD)
    simp only [Specs.Geo05.KModels.angleCosineValue, ne_of_gt hk, hk, ite_false, ite_true,
      oppositeLength_pos hk]
    have hscale (x : ℝ) : Real.sqrt k * (x / Real.sqrt k) = x := by
      rw [mul_comm, div_mul_cancel₀ _ hr.ne']
    obtain ⟨hl, hu⟩ := sphericalArgument_mem hs.le θ
    rw [hscale, Real.cos_arccos hl hu]
    apply (div_eq_iff hs.ne').2
    unfold sphericalArgument
    ring

private theorem exists_hinge {k a b c : ℝ} (h : AngleDefined k a b c) :
    ∃ θ ∈ Icc 0 Real.pi, oppositeLength k a b θ = c := by
  obtain ⟨hadm, ha, hb⟩ := h
  obtain ⟨haD, hbD, _⟩ := sidesLtD hadm
  have hrange := oppositeLengthRange ha hb haD hbD
  have hmem : c ∈ oppositeLength k a b '' Icc 0 Real.pi := by
    rw [hrange]
    rcases hadm with ⟨_, _, _, h₁, h₂, h₃, hper⟩
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    split_ifs with hk
    · have hsum : a + b + c < 2 * (D k).toReal := hper hk
      exact le_min h₃ (by linarith)
    · exact h₃
  exact hmem

theorem angleCosineMem {k a b c : ℝ} (h : AngleDefined k a b c) :
    angleCosine k a b c ∈ Icc (-1) 1 := by
  obtain ⟨θ, _, rfl⟩ := exists_hinge h
  obtain ⟨haD, hbD, _⟩ := sidesLtD h.1
  rw [angleCosine_oppositeLength h.2.1 h.2.2 haD hbD]
  exact ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩

theorem comparisonAngleMem {k a b c : ℝ} (_h : AngleDefined k a b c) :
    comparisonAngle k a b c ∈ Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem cosComparisonAngle {k a b c : ℝ} (h : AngleDefined k a b c) :
    Real.cos (comparisonAngle k a b c) = angleCosine k a b c :=
  Real.cos_arccos (angleCosineMem h).1 (angleCosineMem h).2

theorem comparisonAngleOppositeLength {k a b θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi)
    (h : AngleDefined k a b (oppositeLength k a b θ)) :
    comparisonAngle k a b (oppositeLength k a b θ) = θ := by
  obtain ⟨haD, hbD, _⟩ := sidesLtD h.1
  change Real.arccos (angleCosine k a b (oppositeLength k a b θ)) = θ
  rw [angleCosine_oppositeLength h.2.1 h.2.2 haD hbD, Real.arccos_cos hθ.1 hθ.2]

theorem oppositeLengthComparisonAngle {k a b c : ℝ} (h : AngleDefined k a b c) :
    oppositeLength k a b (comparisonAngle k a b c) = c := by
  obtain ⟨θ, hθ, rfl⟩ := exists_hinge h
  rw [comparisonAngleOppositeLength hθ h]

theorem comparisonAngleSelf {k a : ℝ} (ha : 0 < a) (haD : ENNReal.ofReal a < D k) :
    comparisonAngle k a a 0 = 0 := by
  have h := (oppositeLengthEndpoints ha ha haD haD).1
  rw [sub_self, abs_zero] at h
  change Real.arccos (angleCosine k a a 0) = 0
  have hcos := angleCosine_oppositeLength (θ := 0) ha ha haD haD
  rw [h, Real.cos_zero] at hcos
  rw [hcos, Real.arccos_one]

theorem continuousOnComparisonAngle (k : ℝ) :
    ContinuousOn (fun x : ℝ × ℝ × ℝ => comparisonAngle k x.1 x.2.1 x.2.2)
      {x | AngleDefined k x.1 x.2.1 x.2.2} := by
  intro x hx
  obtain ⟨h, ha, hb⟩ := hx
  obtain ⟨haD, hbD, _⟩ := sidesLtD h
  apply ContinuousAt.continuousWithinAt
  change ContinuousAt (fun y : ℝ × ℝ × ℝ =>
    Real.arccos (Specs.Geo05.KModels.angleCosineValue k y.1 y.2.1 y.2.2)) x
  apply ContinuousAt.arccos
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp only [Specs.Geo05.KModels.angleCosineValue, ne_of_lt hk, not_lt.mpr hk.le, ite_false]
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    exact (mul_pos (hyperbolicSinh_pos hk ha) (hyperbolicSinh_pos hk hb)).ne'
  · simp only [Specs.Geo05.KModels.angleCosineValue, ite_true]
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    exact (mul_pos (mul_pos (by norm_num) ha) hb).ne'
  · simp only [Specs.Geo05.KModels.angleCosineValue, ne_of_gt hk, hk, ite_false, ite_true]
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    exact (mul_pos (sphericalSin_pos hk ha haD) (sphericalSin_pos hk hb hbD)).ne'

theorem comparisonAngleMonotone (k a b : ℝ) :
    MonotoneOn (comparisonAngle k a b) {c | AngleDefined k a b c} := by
  intro c hc d hd hcd
  obtain ⟨haD, hbD, _⟩ := sidesLtD hc.1
  by_contra! hdc
  have hop := oppositeLengthStrictMono hc.2.1 hc.2.2 haD hbD
    (comparisonAngleMem hd) (comparisonAngleMem hc) hdc
  rw [oppositeLengthComparisonAngle hd, oppositeLengthComparisonAngle hc] at hop
  exact (not_lt.mpr hcd) hop

theorem flatPolynomial {a b c : ℝ} (h : AngleDefined 0 a b c) (u v : ℝ) :
    (u * a) ^ 2 + (v * b) ^ 2 - 2 * (u * a) * (v * b) * Real.cos (comparisonAngle 0 a b c) =
      (u ^ 2 - u * v) * a ^ 2 + (v ^ 2 - u * v) * b ^ 2 + u * v * c ^ 2 := by
  have hc := cosComparisonAngle h
  change Real.cos (comparisonAngle 0 a b c) = Specs.Geo05.KModels.angleCosineValue 0 a b c at hc
  simp only [Specs.Geo05.KModels.angleCosineValue, ite_true] at hc
  have hden := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) h.2.1) h.2.2
  have hprod := (eq_div_iff hden.ne').mp hc
  linear_combination -(u * v) * hprod

/-- The polynomial branch of the flat side-point distance agrees with the
hinge formula at the two scaled legs. -/
theorem flatSidePointDistance {a b c : ℝ} (h : AngleDefined 0 a b c) (u v : ℝ) :
    sidePointDistance 0 a b c u v =
      oppositeLength 0 (u * a) (v * b) (comparisonAngle 0 a b c) := by
  simp only [sidePointDistance, Specs.Geo05.KModels.sidePointDistanceValue, h.2.1.ne',
    h.2.2.ne', ite_false, ite_true, oppositeLength_zero, flatArgument]
  rw [flatPolynomial h u v]

end Geo05.KAngles
