import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.HighFixed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section

open Set Function

namespace YeChenExp

def highFixedBand := Specs.YeChenExp.HighFixed.highFixedBand

def highFixedBranch := Specs.YeChenExp.HighFixed.highFixedBranch

theorem highFixedBand_closed_convex (k : ℤ) :
    IsClosed (highFixedBand k) ∧ Convex ℝ (highFixedBand k) := by
  constructor
  · exact (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le (Complex.continuous_im.sub continuous_const).abs continuous_const)
  · have h :
        highFixedBand k =
          {z : ℂ | 1 ≤ z.re} ∩
            ({z : ℂ | 2 * Real.pi * (k : ℝ) - 2 * Real.pi ≤ z.im} ∩
              {z : ℂ | z.im ≤ 2 * Real.pi * (k : ℝ) + 2 * Real.pi}) := by
      ext z
      change (1 ≤ z.re ∧ |z.im - 2 * Real.pi * (k : ℝ)| ≤ 2 * Real.pi) ↔
        (1 ≤ z.re ∧ (_ ≤ z.im ∧ z.im ≤ _))
      rw [abs_le]
      constructor <;> rintro ⟨hre, hlo, hhi⟩ <;> exact ⟨hre, by linarith, by linarith⟩
    rw [h]
    exact (convex_halfSpace_ge Complex.reCLM.toLinearMap.isLinear _).inter
      ((convex_halfSpace_ge Complex.imCLM.toLinearMap.isLinear _).inter
        (convex_halfSpace_le Complex.imCLM.toLinearMap.isLinear _))

private theorem hasDerivAt_highFixedBranch (c : ℂ) (k : ℤ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (highFixedBranch c k) z⁻¹ z := by
  have hlog := Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hz))
  exact (hlog.sub_const (Complex.log c)).add_const _

private theorem f_highFixedBranch {c z : ℂ} (hc : c ≠ 0) (hz : z ≠ 0) (k : ℤ) :
    f c (highFixedBranch c k z) = z := by
  change c * Complex.exp (Complex.log z - Complex.log c +
    (k : ℂ) * (2 * Real.pi * Complex.I)) = z
  rw [Complex.exp_add, Complex.exp_sub, Complex.exp_log hz, Complex.exp_log hc,
    Complex.exp_int_mul_two_pi_mul_I, mul_one, mul_div_cancel₀ _ hc]

private theorem band_im_lower {k : ℤ} {z : ℂ} (hz : z ∈ highFixedBand k) :
    2 * Real.pi * ((k : ℝ) - 1) ≤ z.im := by
  have h := (abs_le.mp hz.2).1
  linarith

theorem high_fixed_points {c : ℂ} (hc : c ≠ 0) :
    ∃ K : ℤ, 2 ≤ K ∧ ∀ k : ℤ, K ≤ k →
      let b := 2 * Real.pi * ((k : ℝ) - 1)
      let Q := highFixedBand k
      let L := highFixedBranch c k
      (∀ z ∈ Q, f c (L z) = z ∧
        Real.log (b / ‖c‖) ≤ (L z).re ∧
        |(L z).im - 2 * Real.pi * (k : ℝ)| ≤ 3 * Real.pi / 2 ∧
        ‖deriv L z‖ ≤ 1 / b) ∧
      1 / b < 1 / 2 ∧ MapsTo L Q Q ∧ LipschitzOnWith (1 / b).toNNReal L Q ∧
      ∃ p ∈ Q, L p = p ∧ f c p = p ∧ p.im ≠ 0 ∧
        multiplier c 1 p = p ∧ Repelling c 1 p := by
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let A := Real.exp 1 * ‖c‖ + 2
  have hpi : 0 < 2 * Real.pi := by positivity
  obtain ⟨K, hK⟩ := exists_int_gt (max 2 (1 + A / (2 * Real.pi)))
  have hK₂ : (2 : ℤ) ≤ K := by exact_mod_cast (le_max_left _ _).trans hK.le
  refine ⟨K, hK₂, fun k hk => ?_⟩
  let b := 2 * Real.pi * ((k : ℝ) - 1)
  let Q := highFixedBand k
  let L := highFixedBranch c k
  have hₖ : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hAb : A < b := by
    have h : 1 + A / (2 * Real.pi) < (k : ℝ) :=
      ((le_max_right _ _).trans_lt hK).trans_le hₖ
    simpa only [b, mul_comm (2 * Real.pi)] using
      (div_lt_iff₀ hpi).mp (show A / (2 * Real.pi) < (k : ℝ) - 1 by linarith)
  have hExp : 0 < Real.exp 1 * ‖c‖ := mul_pos (Real.exp_pos _) hcn
  have hb₂ : 2 < b := by dsimp [A] at hAb; linarith
  have hb : 0 < b := by linarith
  have hlog : 1 ≤ Real.log (b / ‖c‖) :=
    (Real.le_log_iff_exp_le (div_pos hb hcn)).2 ((le_div_iff₀ hcn).2
      (by dsimp [A] at hAb; linarith))
  have hre (z : ℂ) (hz : z ∈ Q) : 0 < z.re := zero_lt_one.trans_le hz.1
  have hbounds (z : ℂ) (hz : z ∈ Q) :
      f c (L z) = z ∧ Real.log (b / ‖c‖) ≤ (L z).re ∧
      |(L z).im - 2 * Real.pi * (k : ℝ)| ≤ 3 * Real.pi / 2 ∧
      ‖deriv L z‖ ≤ 1 / b := by
    have hnorm : b ≤ ‖z‖ := (band_im_lower hz).trans (Complex.im_le_norm z)
    have hzn := hb.trans_le hnorm
    have harg := Complex.abs_arg_le_pi_div_two_iff.mpr (hre z hz).le
    refine ⟨f_highFixedBranch hc (norm_pos_iff.mp hzn) k, ?_, ?_, ?_⟩
    · have h := Real.log_le_log hb hnorm
      change Real.log (b / ‖c‖) ≤
        (Complex.log z - Complex.log c + (k : ℂ) * (2 * Real.pi * Complex.I)).re
      simp [Complex.add_re, Complex.sub_re, Complex.log_re, Complex.mul_re, Complex.mul_im,
        Real.log_div hb.ne' hcn.ne']
      linarith
    · have harg_c := Complex.abs_arg_le_pi c
      change |(Complex.log z - Complex.log c +
        (k : ℂ) * (2 * Real.pi * Complex.I)).im - 2 * Real.pi * (k : ℝ)| ≤ _
      simp only [Complex.add_im, Complex.sub_im, Complex.log_im, Complex.mul_re,
        Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
        Complex.im_ofNat, mul_zero, zero_mul, mul_one, add_zero, sub_zero]
      rw [show z.arg - c.arg + (k : ℝ) * (2 * Real.pi) - 2 * Real.pi * (k : ℝ) =
        z.arg - c.arg by ring]
      exact (abs_sub _ _).trans (by linarith)
    · rw [(hasDerivAt_highFixedBranch c k (hre z hz)).deriv, norm_inv, ← one_div]
      exact one_div_le_one_div_of_le hb hnorm
  have hsmall : 1 / b < (1 : ℝ) / 2 := one_div_lt_one_div_of_lt (by norm_num) hb₂
  have hmaps : MapsTo L Q Q := by
    intro z hz
    exact ⟨hlog.trans (hbounds z hz).2.1,
      (hbounds z hz).2.2.1.trans (by linarith [Real.pi_pos])⟩
  have hLip : LipschitzOnWith (1 / b).toNNReal L Q :=
    (highFixedBand_closed_convex k).2.lipschitzOnWith_of_nnnorm_deriv_le
      (fun z hz => (hasDerivAt_highFixedBranch c k (hre z hz)).differentiableAt)
      (fun z hz => by
        change ‖deriv L z‖ ≤ ((1 / b).toNNReal : ℝ)
        rw [Real.coe_toNNReal _ (by positivity)]
        exact (hbounds z hz).2.2.2)
  have hcontract : ContractingWith (1 / b).toNNReal (hmaps.restrict L Q Q) := by
    refine ⟨?_, hmaps.lipschitzOnWith_iff_restrict.mp hLip⟩
    change ((1 / b).toNNReal : ℝ) < 1
    rw [Real.coe_toNNReal _ (by positivity)]
    linarith
  let x : ℂ := ⟨1, 2 * Real.pi * (k : ℝ)⟩
  have hx : x ∈ Q := by
    change 1 ≤ (1 : ℝ) ∧ |2 * Real.pi * (k : ℝ) - 2 * Real.pi * (k : ℝ)| ≤ 2 * Real.pi
    simpa using hpi.le
  obtain ⟨p, hp, hpL, _, _⟩ := hcontract.exists_fixedPoint'
    (highFixedBand_closed_convex k).1.isComplete hmaps hx (edist_ne_top _ _)
  have hpL' : L p = p := hpL
  have hpf : f c p = p := by simpa only [hpL'] using (hbounds p hp).1
  have hpim : b ≤ p.im := band_im_lower hp
  have hm : multiplier c 1 p = p := by
    simpa [multiplier, hpf] using (hasDerivAt_f c p).deriv
  refine ⟨hbounds, hsmall, hmaps, hLip, p, hp, hpL', hpf, by linarith, hm, ?_⟩
  refine ⟨⟨by norm_num, by simpa using hpf⟩, ?_⟩
  rw [hm]
  linarith [Complex.im_le_norm p]

end YeChenExp
