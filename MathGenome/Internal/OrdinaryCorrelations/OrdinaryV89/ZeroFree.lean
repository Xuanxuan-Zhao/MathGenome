import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ZeroFree
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApConductor
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LCompact

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LDisc
namespace OrdinaryV89.ZeroFree

open DirichletCharacter

private theorem eulerFactor_ne_zero {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - ψ (p : ZMod q) * (p : ℂ) ^ (-s) ≠ 0 := by
  have hp' : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpow : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp' (neg_lt_zero.mpr hs)
  have hnorm : ‖ψ (p : ZMod q) * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)) hpow
  intro heq
  exact (ne_of_lt hnorm) (by rw [← sub_eq_zero.mp heq, norm_one])

private theorem primitive_ne_zero
    (hline : LDiscSpec.lineNonvanishing)
    {δ : ℝ}
    (hcompact : ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (s : ℂ),
      sexticExceptional ψ s.im → 1 - δ < s.re → (q ≠ 1 ∨ s ≠ 1) → ψ.LFunction s ≠ 0)
    {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (hprim : ψ.IsPrimitive)
    (s : ℂ) (hd : 1 - δ < s.re) (hr : 2 - LDiscSpec.discRadius < s.re)
    (hregular : ψ ≠ 1 ∨ s ≠ 1) : ψ.LFunction s ≠ 0 := by
  by_cases hex : sexticExceptional ψ s.im
  · apply hcompact ψ s hex hd
    exact hregular.imp (fun hψ hq ↦ hψ (ψ.level_one' hq)) id
  · apply hline ψ (-s.im) hprim _ s (neg_neg _).symm hr
    simpa only [sexticExceptional, abs_neg] using hex

theorem zero_free_strip_conditional
    (hdisc : LDiscSpec.discNonvanishing) (hline : LDiscSpec.lineNonvanishing) :
    ZeroFreeSpec.zeroFreeStrip := by
  obtain ⟨δ, hδ, hcompact⟩ := LCompact.exceptionalZeroFreeStrip
  have hr : 0 < LDiscSpec.discRadius - 1 := by
    unfold LDiscSpec.discRadius
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  let Δ := min δ (min (LDiscSpec.discRadius - 1) 1)
  refine ⟨⟨Δ, lt_min hδ (lt_min hr zero_lt_one), ?_⟩, ?_, hdisc⟩
  · intro q _ χ s hs hregular
    have hΔδ : Δ ≤ δ := min_le_left _ _
    have hΔr : Δ ≤ LDiscSpec.discRadius - 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hΔ₁ : Δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    have hs₀ : 0 < s.re := by linarith
    obtain ⟨hconductor, hprim, hind, _⟩ := ApConductor.primitiveInducing q χ
    let : NeZero χ.conductor := ⟨hconductor⟩
    have hregular' : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1 := by
      refine hregular.imp (fun hχ hψ ↦ hχ ?_) id
      rw [← hind, hψ, changeLevel_one]
    have hnonzero := primitive_ne_zero hline hcompact χ.primitiveCharacter hprim
      s (by linarith) (by linarith) hregular'
    rw [← hind, LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter hregular']
    exact mul_ne_zero hnonzero
      (Finset.prod_ne_zero_iff.mpr fun p hp ↦
        eulerFactor_ne_zero χ.primitiveCharacter (Nat.prime_of_mem_primeFactors hp) hs₀)
  · intro q _
    refine ⟨?_, LFunctionTrivChar_residue_one⟩
    simpa only [LFunctionTrivChar₁, Function.update_self] using
      LFunctionTrivChar₁_apply_one_ne_zero q

end OrdinaryV89.ZeroFree

theorem _root_.«OrdinaryV89».«ZeroFree».«zero_free_strip» : _root_.«OrdinaryV89».«ZeroFreeSpec».«zeroFreeStrip» :=
  @_root_.«OrdinaryV89».«ZeroFree».«zero_free_strip_conditional» (@_root_.«OrdinaryV89».«LDisc».«disc_nonvanishing») (@_root_.«OrdinaryV89».«LDisc».«line_nonvanishing»)
