import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.MeyerNorm
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.MeyerPairing
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.MeyerResolution
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.ScaleData
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.WaveletCharacterization

noncomputable section
open MeasureTheory Specs.AN06.Fourier FourierAN06.Meyer.Spec
open Specs.FourierAN06.Scales
open scoped ENNReal NNReal
namespace JointExpansions.AN13

private def levelEquiv (d : ℕ) :
    (Σ j, InhomogeneousLevelType d j × Translation d) ≃ InhomogeneousIndex d where
  toFun x := inhomogeneousLevelIndex x.1 x.2.1 x.2.2
  invFun
    | .inl k => ⟨0, ⟨fun _ => false, Or.inl rfl⟩, k⟩
    | .inr (j, ε, k) => ⟨j, ⟨ε.val, Or.inr ε.property⟩, k⟩
  left_inv := by
    rintro ⟨j, ⟨e, h⟩, k⟩
    by_cases he : e = fun _ => false
    · have hj := h.resolve_right (not_not.mpr he)
      subst j e
      simp [inhomogeneousLevelIndex]
    · simp [inhomogeneousLevelIndex, he]
  right_inv := by
    rintro (k | ⟨j, ⟨e, he⟩, k⟩)
    · simp [inhomogeneousLevelIndex]
    · simp [inhomogeneousLevelIndex, he]

private lemma array_eq {d : ℕ} {s : ℝ} {τ : ScaleExponent}
    (ht : τ.val ≠ ⊤) (hp : τ.val.toReal ≠ 0)
    (hw : s + d / 2 - (d : ℝ) / τ.val.toReal = 0)
    (a : InhomogeneousIndex d → ℂ) :
    inhomogeneousBesovArrayNorm s τ.val τ.val a =
      ScaleDataSpec.ellQ τ (fun i => ‖a i‖ₑ) := by
  simp only [inhomogeneousBesovArrayNorm, besovArrayExpression, coefficientSequenceNorm,
    hw, dyadicWeight, mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
    ENNReal.rpow_inv_rpow hp, ScaleDataSpec.ellQ, ite_eq_right ht]
  rw [← (levelEquiv d).tsum_eq (fun i => ‖a i‖ₑ ^ τ.val.toReal), ENNReal.tsum_sigma']
  rfl

theorem meyerNorm : meyerNormType := by
  intro d hd φ ψ U V hl h B hb r s τ hs hsd he
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hpos : 0 < s / d := div_pos hs hd'
  have hle : s / d ≤ 1 / 2 := (div_le_iff₀ hd').mpr (by linarith)
  have hp : 0 < τ.val.toReal := by
    by_contra! hn
    have hz := le_antisymm hn ENNReal.toReal_nonneg
    rw [hz, div_zero] at he
    linarith
  have ht := (ENNReal.toReal_pos_iff.mp hp).2
  have h1 : 1 ≤ τ.val := by
    apply (ENNReal.toReal_le_toReal (by simp) ht.ne).mp
    rw [ENNReal.toReal_one]
    linarith [(div_le_iff₀ hp).mp (show 1 / τ.val.toReal ≤ 1 by linarith)]
  have h2 : τ.val < 2 := by
    apply (ENNReal.toReal_lt_toReal ht.ne (by simp)).mp
    rw [ENNReal.toReal_ofNat]
    linarith [(lt_div_iff₀ hp).mp (show 1 / 2 < 1 / τ.val.toReal by linarith)]
  have hw : s + d / 2 - (d : ℝ) / τ.val.toReal = 0 := by
    rw [show (d : ℝ) / τ.val.toReal = d * (1 / τ.val.toReal) by ring, he,
      mul_add, mul_div_cancel₀ _ hd'.ne']
    ring
  obtain ⟨A, C, hA, hC, bounds, _⟩ :=
    (FourierAN06.Scales.inhomogeneousWaveletCharacterization hd hl h r s
      τ.val τ.val h1 ht h1 ht).1
  have hc : 0 < C * (2 : ℝ≥0) ^ d := by positivity
  have both (f : EuclideanL2 d) :
      inhomogeneousBesovNorm r s τ.val τ.val (Lp.toTemperedDistribution f) ≤
        ↑(C * (2 : ℝ≥0) ^ d) * ScaleDataSpec.ellQ τ (fun i => ‖B.repr f i‖ₑ) ∧
      ScaleDataSpec.ellQ τ (fun i => ‖B.repr f i‖ₑ) ≤
        A * inhomogeneousBesovNorm r s τ.val τ.val (Lp.toTemperedDistribution f) := by
    have b := bounds (Lp.toTemperedDistribution f)
    rw [funext (hb f)] at b
    have a := FourierAN06.Scales.inhomogeneousBesovArrayNorm_comparison
      s τ.val τ.val h1 ht h1 ht (B.repr f)
    rw [array_eq ht.ne hp.ne' hw] at a
    refine ⟨b.2.trans ?_, a.1.trans b.1⟩
    rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat, mul_assoc]
    exact mul_le_mul_right a.2 _
  refine ⟨h1, h2, ⟨_, _, hc, hA, both⟩, ?_⟩
  intro R hr
  refine ⟨_, _, hc, hA, ?_⟩
  intro f
  have eq (i) : ‖B.repr (Complex.ofRealCLM.compLp f) i‖ₑ = ‖R.repr f i‖ₑ := by
    rw [hr, ← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  simpa only [eq] using both (Complex.ofRealCLM.compLp f)

end JointExpansions.AN13
