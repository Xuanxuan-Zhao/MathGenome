import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApPhase

namespace OrdinaryV89.ApPhase

open Specs.OrdinaryV89.ApPhase
open LocalUniformity (additivePhase)

noncomputable section

def c : ℝ → ℝ := Real.cos

def s : ℝ → ℝ := Real.sin

def a : ℝ := Real.pi / 2

theorem exponentialCoordinates (t : ℝ) :
    Complex.exp ((t : ℂ) * Complex.I) = (c t : ℂ) + (s t : ℂ) * Complex.I ∧
    HasDerivAt c (-s t) t ∧ HasDerivAt s (c t) t ∧ c t ^ 2 + s t ^ 2 = 1 := by
  exact ⟨Complex.exp_ofReal_mul_I t, Real.hasDerivAt_cos t, Real.hasDerivAt_sin t,
    Real.cos_sq_add_sin_sq t⟩

theorem cosineAtTwo : c 2 ≤ -(1 / 3 : ℝ) := by
  change Real.cos 2 ≤ -(1 / 3 : ℝ)
  calc
    Real.cos 2 = 2 * Real.cos 1 ^ 2 - 1 := by simpa using Real.cos_two_mul 1
    _ ≤ 2 * (5 / 9 : ℝ) ^ 2 - 1 := by
      gcongr
      · exact Real.cos_one_pos.le
      · exact Real.cos_one_le
    _ ≤ -(1 / 3 : ℝ) := by norm_num

theorem firstPositiveZero :
    0 < a ∧ c a = 0 ∧ (∀ t ∈ Set.Ioo 0 a, c t ≠ 0) ∧
    s a = 1 ∧ StrictMonoOn s (Set.Icc 0 a) := by
  refine ⟨Real.pi_div_two_pos, Real.cos_pi_div_two, ?_, Real.sin_pi_div_two, ?_⟩
  · intro t ht
    exact (Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans ht.1, ht.2⟩).ne'
  · exact Real.strictMonoOn_sin.mono (fun _ ht ↦
      ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans ht.1, ht.2⟩)

theorem quarterTurn (t : ℝ) : c (t + a) = -s t ∧ s (t + a) = c t := by
  exact ⟨Real.cos_add_pi_div_two t, Real.sin_add_pi_div_two t⟩

theorem sineBounds (t : ℝ) (ht : t ∈ Set.Icc 0 a) : t / a ≤ s t ∧ s t ≤ t := by
  refine ⟨?_, Real.sin_le ht.1⟩
  change t / (Real.pi / 2) ≤ Real.sin t
  convert Real.mul_le_sin ht.1 ht.2 using 1
  ring

private theorem toCircle_coe (t : ℝ) :
    (AddCircle.toCircle (t : UnitAddCircle) : ℂ) = additivePhase t := by
  simp [AddCircle.toCircle_apply_mk, additivePhase]

theorem circleIdentification : CircleIdentification := by
  refine ⟨AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero, ?_, ?_⟩
  · intro x y
    simp only [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]
  · intro t
    constructor
    · rw [AddCircle.homeomorphCircle_apply]
      exact toCircle_coe t
    · rfl

theorem nearestInteger : NearestInteger := by
  intro t
  refine ⟨UnitAddCircle.norm_eq, ?_⟩
  intro n
  rw [UnitAddCircle.norm_eq]
  exact round_le t n

private theorem coe_eq_zero_iff_int (t : ℝ) :
    (t : UnitAddCircle) = 0 ↔ ∃ n : ℤ, (n : ℝ) = t := by
  simpa [zsmul_eq_mul] using (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := t))

private theorem coe_int_eq_zero (n : ℤ) : ((n : ℝ) : UnitAddCircle) = 0 :=
  (coe_eq_zero_iff_int n).mpr ⟨n, rfl⟩

theorem integerEndpoints : IntegerEndpoints := by
  have phase_eq_one (t : ℝ) : additivePhase t = 1 ↔ (t : UnitAddCircle) = 0 := by
    rw [← toCircle_coe t, Circle.coe_eq_one, ← AddCircle.toCircle_zero (T := (1 : ℝ))]
    exact (AddCircle.injective_toCircle one_ne_zero).eq_iff
  refine ⟨fun n ↦ ⟨(phase_eq_one n).mpr (coe_int_eq_zero n), ?_⟩, ?_⟩
  · rw [coe_int_eq_zero, norm_zero]
  · intro t
    exact (phase_eq_one t).trans (coe_eq_zero_iff_int t)

private theorem chord_eq (t : ℝ) :
    ‖1 - additivePhase t‖ = 2 * Real.sin (Real.pi * ‖(t : UnitAddCircle)‖) := by
  let u : ℝ := t - (round t : ℝ)
  have hclass : (u : UnitAddCircle) = (t : UnitAddCircle) := by
    rw [show u = t - (round t : ℝ) from rfl, AddCircle.coe_sub, coe_int_eq_zero, sub_zero]
  have hphase : additivePhase u = additivePhase t := by
    rw [← toCircle_coe u, ← toCircle_coe t, hclass]
  have hnorm : ‖(t : UnitAddCircle)‖ = |u| := UnitAddCircle.norm_eq
  have hu : |u| ≤ 1 / 2 := by
    rw [← hnorm]
    simpa using (AddCircle.norm_le_half_period 1 (x := (t : UnitAddCircle)) one_ne_zero)
  have hangle : |Real.pi * u| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left hu Real.pi_pos.le]
  rw [← hphase, hnorm, norm_sub_rev, additivePhase, mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * Real.pi * u) / 2 = Real.pi * u by ring, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : 0 < (2 : ℝ)),
    Real.abs_sin_eq_sin_abs_of_abs_le_pi (hangle.trans (by linarith [Real.pi_pos])),
    abs_mul, abs_of_pos Real.pi_pos]

theorem chordBounds : ChordBounds := by
  intro t
  have hhalf : ‖(t : UnitAddCircle)‖ ≤ 1 / 2 := by
    simpa using (AddCircle.norm_le_half_period 1 (x := (t : UnitAddCircle)) one_ne_zero)
  have hsin := sineBounds (Real.pi * ‖(t : UnitAddCircle)‖) ⟨by positivity, by
    change Real.pi * ‖(t : UnitAddCircle)‖ ≤ Real.pi / 2
    linarith [mul_le_mul_of_nonneg_left hhalf Real.pi_pos.le]⟩
  have hscale : Real.pi * ‖(t : UnitAddCircle)‖ / a = 2 * ‖(t : UnitAddCircle)‖ := by
    unfold a
    field_simp [Real.pi_ne_zero]
  rw [hscale] at hsin
  simp only [s] at hsin
  rw [chord_eq]
  constructor <;> linarith [hsin.1, hsin.2]

end

end OrdinaryV89.ApPhase
