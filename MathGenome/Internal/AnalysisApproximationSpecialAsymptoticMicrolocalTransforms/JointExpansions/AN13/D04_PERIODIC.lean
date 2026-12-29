import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D04_PERIODIC
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.AliasPower
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.StripDecay

namespace JointExpansions.AN13.Periodic
open Specs.JointExpansions.AN13.Periodic (NonzeroFreq periodicErrorType periodicSharpType periodicStripType)

theorem periodicError : periodicErrorType := by
  intro n hn f a ha hf
  refine ⟨aliasing n hn a f ha hf, ?_⟩
  intro s hs he
  obtain ⟨_, g, hg, h⟩ := aliasPower s hs a he
  have eq : f = g := ContinuousMap.ext fun x => (hf x).unique (hg x)
  rw [eq]
  exact h n hn

theorem periodicSharp : periodicSharpType := by
  intro s hs n hn
  let c := Real.sqrt 2 * (n : ℝ) ^ (-s)
  let f : C(Circle, ℂ) := ⟨fun x => ↑(c * cosMode n x), by fun_prop⟩
  obtain ⟨a, ha, hf, he, herr⟩ := aliasPowerWitness s hs n hn
  refine ⟨f, a, ha, hf, he, ?_⟩
  have eq : sampleMean n f - (∫ x, f x ∂haar) = (c : ℂ) := herr
  rw [eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold c; positivity : 0 ≤ c)]

private theorem twoTails (t : ℝ) (ht : 0 < t) :
    HasSum (fun k : NonzeroFreq => Real.exp (-t * |(k.val : ℝ)|))
      (2 / (Real.exp t - 1)) := by
  let w (k : ℤ) := Real.exp (-t * |(k : ℝ)|)
  have hl := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hp := (Real.exp_pos (-t)).le
  have hg := summable_geometric_of_lt_one hp hl
  have hwNat (j : ℕ) : w j = Real.exp (-t) ^ j := by
    simp only [w, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ _),
      mul_comm (-t), Real.exp_nat_mul]
  have he : Function.Even w := by intro k; simp [w]
  have hw : Summable w := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa only [he _, hwNat] using hg
  have eq := hw.tsum_subtype_add_tsum_subtype_compl {0}
  rw [tsum_singleton, tsum_int_eq_zero_add_two_mul_tsum_pnat he hw,
    tsum_pnat_eq_tsum_succ (f := fun j : ℕ => w j), nsmul_eq_mul, Nat.cast_ofNat] at eq
  refine (hw.subtype (fun k => k ≠ 0)).hasSum_iff.mpr ?_
  change (∑' k : NonzeroFreq, w k.val) = _
  refine (add_left_cancel eq).trans ?_
  simp_rw [hwNat, pow_succ]
  rw [hg.tsum_mul_right, tsum_geometric_of_lt_one hp hl, Real.exp_neg]
  have h := Real.exp_pos t
  have h' := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  rw [show 1 - (Real.exp t)⁻¹ = (Real.exp t - 1) / Real.exp t by field_simp]
  field_simp

theorem periodicStrip : periodicStripType := by
  intro n hn f F ρ M hr hf hd hp he
  obtain ⟨hb, ha, hs⟩ := stripDecay f F ρ M hr hf hd hp he
  rw [aliasing n hn _ f ha hs]
  have hnR : 0 < (n : ℝ) := by positivity
  have geom := (twoTails (ρ * n) (mul_pos hr hnR)).mul_left M
  have bound (l : NonzeroFreq) : ‖coefficient f (l.val * (n : ℤ))‖ ≤
      M * Real.exp (-(ρ * n) * |(l.val : ℝ)|) := by
    refine (hb _).trans (le_of_eq ?_)
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hnR]
    congr 2
    ring
  have h := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bound geom.summable
  refine (norm_tsum_le_tsum_norm h).trans ((h.tsum_le_tsum bound geom.summable).trans ?_)
  rw [geom.tsum_eq]
  exact le_of_eq (by ring)

end JointExpansions.AN13.Periodic
