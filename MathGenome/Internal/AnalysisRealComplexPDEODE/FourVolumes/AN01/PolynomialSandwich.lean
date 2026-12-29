import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.PolynomialSandwich
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.LittlewoodData
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D03_10
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace FourVolumes.AN01.Littlewood

private def ramp (a c x : ℝ) := min 1 (max 0 ((x - a) / (c - a)))

private lemma leftRamp {a c x : ℝ} (h : a < c) (hx : x ≤ a) : ramp a c x = 0 := by
  unfold ramp
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
    (sub_nonneg.mpr h.le)), min_eq_right zero_le_one]

private lemma rightRamp {a c x : ℝ} (h : a < c) (hx : c ≤ x) : ramp a c x = 1 := by
  exact min_eq_left (le_max_of_le_right ((one_le_div (sub_pos.mpr h)).mpr
    (sub_le_sub_right hx a)))

private lemma rampBounds (a c x : ℝ) : 0 ≤ ramp a c x ∧ ramp a c x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

private lemma extendRamp {a c : ℝ} (ha : 0 < a) (hac : a < c) (hc : c < 1) :
    ∃ g : C(Set.Icc (0 : ℝ) 1, ℝ), ∀ x : Set.Icc (0 : ℝ) 1,
      (x : ℝ) + x.val * (1 - x.val) * g x = ramp a c x := by
  have hr : Continuous (ramp a c) := by unfold ramp; fun_prop
  let G : ℝ → ℝ := fun x =>
    ramp a c x / max x a - (1 - ramp a c x) / max (1 - x) (1 - c)
  have hG : Continuous G := by
    unfold G
    refine (hr.div (continuous_id.max continuous_const) (fun x =>
      (lt_of_lt_of_le ha (le_max_right x a)).ne')).sub ?_
    exact (continuous_const.sub hr).div
      ((continuous_const.sub continuous_id).max continuous_const)
      (fun x => (lt_of_lt_of_le (sub_pos.mpr hc) (le_max_right (1 - x) (1 - c))).ne')
  refine ⟨⟨fun x => G x.val, hG.comp continuous_subtype_val⟩, ?_⟩
  rintro ⟨x, hx⟩
  change x + x * (1 - x) * G x = ramp a c x
  have h₁ : x * (ramp a c x / max x a) = ramp a c x := by
    rcases le_total x a with h | h
    · simp [leftRamp hac h]
    rw [max_eq_left h, mul_div_cancel₀ _ (ha.trans_le h).ne']
  have h₂ : (1 - x) * ((1 - ramp a c x) / max (1 - x) (1 - c)) = 1 - ramp a c x := by
    rcases le_total c x with h | h
    · simp [rightRamp hac h]
    rw [max_eq_left (sub_le_sub_left h 1), mul_div_cancel₀ _ (sub_pos.mpr (h.trans_lt hc)).ne']
  unfold G
  linear_combination (1 - x) * h₁ - x * h₂

open Polynomial in
private lemma approximateRamp {a c η : ℝ} (ha : 0 < a) (hac : a < c) (hc : c < 1)
    (hη : 0 < η) :
    ∃ L U : Polynomial ℝ,
      L.eval 0 = 0 ∧ L.eval 1 = 1 ∧ U.eval 0 = 0 ∧ U.eval 1 = 1 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        (L.eval x ≤ ramp a c x ∧ ramp a c x - L.eval x ≤ 2 * η * x * (1 - x)) ∧
        (ramp a c x ≤ U.eval x ∧ U.eval x - ramp a c x ≤ 2 * η * x * (1 - x)) := by
  obtain ⟨g, hg⟩ := extendRamp ha hac hc
  obtain ⟨q, hq⟩ := polynomialApproximationUnitInterval g η hη
  have he : Continuous (fun y : Set.Icc (0 : ℝ) 1 => |q.eval y.val - g y|) :=
    ((q.continuous.comp continuous_subtype_val).sub g.continuous).abs
  refine ⟨X + X * (1 - X) * (q - C η), X + X * (1 - X) * (q + C η),
    by simp, by simp, by simp, by simp, ?_⟩
  intro x hx
  have err : |q.eval x - g ⟨x, hx⟩| < η :=
    lt_of_le_of_lt (le_ciSup (isCompact_range he).bddAbove ⟨x, hx⟩) hq
  obtain ⟨hl, hu⟩ := abs_lt.mp err
  have hw := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have lo := mul_le_mul_of_nonneg_left hl.le hw
  have hi := mul_le_mul_of_nonneg_left hu.le hw
  have eq : x + x * (1 - x) * g ⟨x, hx⟩ = ramp a c x := hg ⟨x, hx⟩
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_one, eval_C]
  constructor <;> constructor <;> linarith only [lo, hi, eq]

private lemma compareRamps {δ x : ℝ} (hd : 0 < δ) (hx : x ≤ 1) :
    ramp b (b + δ) x ≤ H x ∧ H x ≤ ramp (b - δ) b x ∧
    H x - ramp b (b + δ) x ≤ (if x ∈ Set.Icc (b - δ) (b + δ) then (1 : ℝ) else 0) ∧
    ramp (b - δ) b x - H x ≤ (if x ∈ Set.Icc (b - δ) (b + δ) then (1 : ℝ) else 0) := by
  have h₁ : b - δ < b := sub_lt_self _ hd
  have h₂ : b < b + δ := lt_add_of_pos_right _ hd
  by_cases h : b ≤ x
  · have e : H x = 1 := if_pos ⟨h, hx⟩
    rw [e, rightRamp h₁ h]
    refine ⟨(rampBounds ..).2, le_rfl, ?_⟩
    by_cases h' : x ≤ b + δ
    · rw [if_pos (show x ∈ Set.Icc (b - δ) (b + δ) from ⟨h₁.le.trans h, h'⟩)]
      exact ⟨sub_le_self _ (rampBounds ..).1, by norm_num⟩
    · rw [if_neg (fun hm => h' hm.2), rightRamp h₂ (le_of_not_ge h')]
      simp
  · have e : H x = 0 := if_neg (fun hm => h hm.1)
    rw [e, leftRamp h₂ (le_of_not_ge h)]
    refine ⟨le_rfl, (rampBounds ..).1, ?_⟩
    by_cases h' : b - δ ≤ x
    · rw [if_pos (show x ∈ Set.Icc (b - δ) (b + δ) from ⟨h', (le_of_not_ge h).trans h₂.le⟩)]
      simp only [sub_zero]
      exact ⟨zero_le_one, (rampBounds ..).2⟩
    · rw [if_neg (fun hm => h' hm.1), leftRamp h₁ (le_of_not_ge h')]
      simp

theorem polynomialSandwich (δ η : ℝ) (hd : 0 < δ) (hm : δ < min b (1 - b)) (he : 0 < η) :
    ∃ L U : Polynomial ℝ,
      L.eval 0 = 0 ∧ L.eval 1 = 1 ∧ U.eval 0 = 0 ∧ U.eval 1 = 1 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        L.eval x ≤ H x ∧ H x ≤ U.eval x ∧
        |L.eval x - H x| ≤ (if x ∈ Set.Icc (b - δ) (b + δ) then 1 else 0) + 2 * η * x * (1 - x) ∧
        |U.eval x - H x| ≤ (if x ∈ Set.Icc (b - δ) (b + δ) then 1 else 0) + 2 * η * x * (1 - x) := by
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hm
  obtain ⟨L, _, L₀, L₁, _, _, hL⟩ :=
    approximateRamp (hd.trans h₁) (lt_add_of_pos_right b hd) (by linarith) he
  obtain ⟨_, U, _, _, U₀, U₁, hU⟩ :=
    approximateRamp (sub_pos.mpr h₁) (sub_lt_self b hd) (by linarith) he
  refine ⟨L, U, L₀, L₁, U₀, U₁, ?_⟩
  intro x hx
  obtain ⟨hl, el⟩ := (hL x hx).1
  obtain ⟨hu, eu⟩ := (hU x hx).2
  obtain ⟨hl', hu', el', eu'⟩ := compareRamps hd hx.2
  have lower := hl.trans hl'
  have upper := hu'.trans hu
  refine ⟨lower, upper, ?_, ?_⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr lower)]
    linarith only [el, el']
  · rw [abs_of_nonneg (sub_nonneg.mpr upper)]
    linarith only [eu, eu']

end FourVolumes.AN01.Littlewood
