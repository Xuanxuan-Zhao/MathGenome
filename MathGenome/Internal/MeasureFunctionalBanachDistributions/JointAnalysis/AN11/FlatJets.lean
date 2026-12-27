import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.FlatJets

/-! Simultaneous normal jets and their data norm (AN11-C05-06). -/
noncomputable section
open P102.U4 P102.Trace
open scoped ENNReal
namespace JointAnalysis.AN11

abbrev normalIndex := @Expected.normalIndexValue
abbrev normalDerivative := @Expected.normalDerivativeValue
abbrev flatJet := @Expected.flatJetValue
abbrev jetSmoothness := @Expected.jetSmoothnessValue
abbrev jetFactor := @Expected.jetFactorValue
abbrev JetData := @Expected.JetDataValue
abbrev jetDataNorm := @Expected.jetDataNormValue

variable {n m : ℕ} {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem normalDerivative_underlying (j : Fin m) (u : Sobolev 𝕜 (halfSpace n) m p) :
    sobolevUnderlying (normalDerivative j u) = sobolevDerivative u (normalIndex n j) :=
  (Expected.normalDerivative_mem j u).choose_spec

/-- Evaluate the jet using any first-order representative of the selected derivative. -/
theorem flatJet_eq (hp : p ≠ ∞)
    (T : HalfSobolev n 𝕜 p →L[𝕜] BoundaryLp n 𝕜 p) (hT : IsFlatTrace T)
    (j : Fin m) (u : Sobolev 𝕜 (halfSpace n) m p) (v : HalfSobolev n 𝕜 p)
    (hv : sobolevUnderlying v = sobolevDerivative u (normalIndex n j)) :
    flatJet hp T hT j u = T v :=
  congrArg T (P102.U4.sobolevUnderlying_injective (halfSpace n) 1 p
    ((normalDerivative_underlying j u).trans hv.symm))

theorem jetSmoothness_cases (hp : p ≠ ∞) (j : Fin m) :
    (p = 1 ∧ j.val + 1 = m ∧ jetSmoothness p j = 0) ∨
      0 < jetSmoothness p j := by
  unfold jetSmoothness Expected.jetSmoothnessValue
  rcases (Fact.out : 1 ≤ p).eq_or_lt with he | h
  · subst p
    rw [ENNReal.toReal_one, div_one]
    rcases (show j.val + 1 ≤ m from j.isLt).eq_or_lt with hj | hj
    · have heq : (j.val : ℝ) + 1 = m := by exact_mod_cast hj
      exact Or.inl ⟨rfl, hj, by linarith⟩
    · have hlt : (j.val : ℝ) + 1 < m := by exact_mod_cast hj
      right
      linarith
  · have ht := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).mpr h
    rw [ENNReal.toReal_one] at ht
    have hinv := one_div_lt_one_div_of_lt zero_lt_one ht
    rw [div_one] at hinv
    have hj : (j.val : ℝ) + 1 ≤ m := by
      exact_mod_cast (show j.val + 1 ≤ m from j.isLt)
    right
    linarith

end JointAnalysis.AN11
