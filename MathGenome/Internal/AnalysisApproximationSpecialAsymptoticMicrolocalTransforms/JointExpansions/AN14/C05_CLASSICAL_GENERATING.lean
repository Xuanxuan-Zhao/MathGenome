import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.HermiteGenerating
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.LaguerreGenerating
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.LegendreGenerating
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.CylinderLaurent
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.JacobiValues
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.JacobiPearson
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C05_CLASSICAL_GENERATING

open Polynomial JointExpansions.AN13 Specs.JointExpansions.AN14 Filter
open scoped Topology
namespace JointExpansions.AN14

private lemma shiftedODE (a b : ℝ) (n : ℕ) (ha : -1 < a) (hb : -1 < b) :
    jacobiOp (a+1) (b+1) (derivative (jacobi a b (n+1))) +
    C (jacobiEigenvalue (a+1) (b+1) n) * derivative (jacobi a b (n+1)) = 0 := by
  have h := congrArg (derivative (R := ℝ)) (jacobiPearson a b (n+1) ha hb)
  simp only [jacobiOp, jacobiEigenvalue, map_add, map_sub, derivative_mul,
    derivative_C, derivative_X, derivative_sq, derivative_one, derivative_ofNat, map_zero,
    Nat.cast_succ, map_mul, map_one, map_ofNat] at h ⊢
  convert h using 1
  ring

private lemma topShift (a b : ℝ) (n : ℕ) (ha : -1 < a) (hb : -1 < b) :
    (derivative (jacobi a b (n+1))).coeff n =
    (((n+1 : ℕ) : ℝ) + a + b + 1) / 2 * (jacobi (a+1) (b+1) n).coeff n := by
  obtain ⟨hd, hl⟩ := jacobiLeading a b (n+1) ha hb
  obtain ⟨hd', hl'⟩ := jacobiLeading (a+1) (b+1) n (by linarith) (by linarith)
  rw [leadingCoeff, hd] at hl
  rw [leadingCoeff, hd'] at hl'
  rw [coeff_derivative, hl, hl', Nat.cast_succ,
    show 2 * ((n : ℝ)+1) + a + b = 2 * n + (a+1) + (b+1) by ring]
  unfold realBinom Specs.JointExpansions.AN13.realBinom
  rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp
  ring

theorem jacobiDerivativeShift (a b : ℝ) (n : ℕ) (ha : -1 < a) (hb : -1 < b) (hn : 1 ≤ n) :
    derivative (jacobi a b n) =
      C (((n : ℝ) + a + b + 1) / 2) * jacobi (a+1) (b+1) (n-1) := by
  cases n with
  | zero => omega
  | succ n =>
    have ha' : -1 < a + 1 := by linarith
    have hb' : -1 < b + 1 := by linarith
    obtain ⟨c, hc⟩ := (jacobiSolutions (a+1) (b+1) n ha' hb' _).mp (shiftedODE a b n ha hb)
    have hne : (jacobi (a+1) (b+1) n).coeff n ≠ 0 := by
      have h := jacobiDegree (a+1) (b+1) n ha' hb'
      have hz : jacobi (a+1) (b+1) n ≠ 0 := by
        intro he
        rw [he, degree_zero] at h
        simp at h
      have ht := leadingCoeff_ne_zero.mpr hz
      rwa [leadingCoeff, (jacobiLeading (a+1) (b+1) n ha' hb').1] at ht
    have ht := topShift a b n ha hb
    rw [hc, coeff_C_mul] at ht
    rw [hc, mul_right_cancel₀ hne ht, Nat.succ_sub_one]

private lemma localLaurent (f : ℤ → ℂ × ℂ → ℂ) (g : ℂ × ℂ → ℂ)
    (hs : ∀ p : ℂ × ℂ, p.2 ≠ 0 → HasSum (fun m => f m p) (g p))
    (hb : ∀ p : ℂ × ℂ, p.2 ≠ 0 → ∃ M : ℤ → ℝ, Summable M ∧
      ∀ᶠ q in 𝓝 p, ∀ m, ‖f m q‖ ≤ M m) :
    HasSumLocallyUniformlyOn f g {p | p.2 ≠ 0} := by
  rw [hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn]
  refine TendstoLocallyUniformlyOn.congr_right (f := fun p => ∑' m, f m p) ?_
    (fun p hp => (hs p hp).tsum_eq)
  intro u hu p hp
  obtain ⟨M, hM, hbound⟩ := hb p hp
  let s := {q | ∀ m, ‖f m q‖ ≤ M m}
  exact ⟨s, mem_nhdsWithin_of_mem_nhds hbound,
    tendstoUniformlyOn_tsum (f := f) (s := s) hM (fun m q hq => hq m) u hu⟩

theorem classicalGenerating : classicalGeneratingType := by
  refine ⟨hermitePhys_generating, hermitePhys_branch, laguerre_generating, laguerre_branch,
    legendreGenerating, cylinder_laurent, ?_, ?_, hermitePhys_recurrence, laguerre_recurrence,
    legendreRecurrence, hermitePhys_derivative, laguerre_derivative, jacobiDerivativeShift⟩
  · refine localLaurent _ _ (fun p hp => (cylinder_laurent p.1 p.2 hp).1) ?_
    intro p hp
    obtain ⟨M, hM, h⟩ := cylinder_laurent_normal p hp
    exact ⟨M, hM, h.mono fun _ hq m => (hq m).1⟩
  · refine localLaurent _ _ (fun p hp => (cylinder_laurent p.1 p.2 hp).2) ?_
    intro p hp
    obtain ⟨M, hM, h⟩ := cylinder_laurent_normal p hp
    exact ⟨M, hM, h.mono fun _ hq m => (hq m).2⟩

end JointExpansions.AN14
