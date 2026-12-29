import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.PolynomialSandwich
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.SamplingError
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.PolynomialAbelLimit
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.OneSidedSqueeze

open SingleVariableAnalysis Filter
open scoped Topology

namespace FourVolumes.AN01
open Littlewood

private theorem smallTransition (M ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < min b (1 - b) ∧
      M * ((-Real.log (b - δ) - -Real.log (b + δ)) / -Real.log (b + δ) + 2 * δ) < ε := by
  have hb : 0 < b := Real.exp_pos _
  have hb' : b < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlog : Real.log b = -1 := Real.log_exp _
  let f := fun δ : ℝ =>
    M * ((-Real.log (b - δ) - -Real.log (b + δ)) / -Real.log (b + δ) + 2 * δ)
  have hc : ContinuousAt f 0 := by
    have hp := (continuousAt_const (y := b) |>.add (continuousAt_id (x := (0 : ℝ)))).log
      (by simpa using hb.ne')
    have hm := (continuousAt_const (y := b) |>.sub (continuousAt_id (x := (0 : ℝ)))).log
      (by simpa using hb.ne')
    exact continuousAt_const.mul (((hm.neg.sub hp.neg).div hp.neg
      (by simp [hlog])).add (continuousAt_const.mul continuousAt_id))
  have hf : f 0 < ε := by simpa [f] using hε
  have he : ∀ᶠ δ in 𝓝[>] (0 : ℝ), f δ < ε :=
    (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hf)
  have hd : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < min b (1 - b) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min hb (sub_pos.mpr hb')))
  have hp : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  exact (hp.and (hd.and he)).exists

/-- Littlewood's one-sided theorem for real series. -/
theorem realLittlewood (a : ℕ → ℝ) (S M : ℝ) (h : RealAbelHasSum a S)
    (hM : 0 ≤ M) (ha : ∀ n : ℕ, 1 ≤ n → -M ≤ (n : ℝ) * a n) :
    RealSeriesHasSum a S := by
  obtain ⟨A, hA, hlim⟩ := h
  rw [realSeriesHasSum_iff, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hd, hm, hsmall⟩ := smallTransition M ε hε
  obtain ⟨L, U, l0, l1, u0, u1, hp⟩ := polynomialSandwich δ δ hd hm hd
  obtain ⟨_, _, _, qL, _, hl⟩ := polynomialAbelLimit a S A hA hlim L l0 l1
  obtain ⟨_, _, _, qU, _, hu⟩ := polynomialAbelLimit a S A hA hlim U u0 u1
  have el := samplingError δ δ hd hm hd L (fun x hx => (hp x hx).2.2.1)
  have eu := samplingError δ δ hd hm hd U (fun x hx => (hp x hx).2.2.2)
  let α := -Real.log (b + δ)
  let β := -Real.log (b - δ)
  have hα : 0 < α := (el ⟨1, by decide⟩).1
  have hv : Tendsto (fun N : {n : ℕ // 0 < n} => (N.val : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (⟨k+1, Nat.succ_pos k⟩ : {n : ℕ // 0 < n})] with N hN
    exact (Nat.le_succ k).trans hN
  let B := fun N : {n : ℕ // 0 < n} =>
    M * ((β - α) / α + 1 / (α * N.val) + 2 * δ)
  let c := M * ((β - α) / α + 2 * δ)
  have hc : c < ε := hsmall
  have hB : Tendsto B atTop (𝓝 c) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (hv.const_mul_atTop hα)
    simpa only [add_zero] using!
      (((ht.const_add ((β - α) / α)).add_const (2 * δ)).const_mul M)
  have low := (hl.sub hB).eventually (lt_mem_nhds (show S - ε < S - c by linarith))
  have high := (hu.add hB).eventually (gt_mem_nhds (show S + c < S + ε by linarith))
  obtain ⟨K, hK⟩ := eventually_atTop.1 (low.and high)
  filter_upwards [eventually_ge_atTop K.val] with n hn
  let N : {n : ℕ // 0 < n} := ⟨n, K.property.trans_le hn⟩
  obtain ⟨hlo, hhi⟩ := hK N hn
  obtain ⟨eL, heL⟩ := (el N).2
  obtain ⟨eU, heU⟩ := (eu N).2
  obtain ⟨sl, su⟩ := oneSidedSqueeze a M hM ha L U
    (fun x hx => (hp x hx).1) (fun x hx => (hp x hx).2.1)
    l1 u1 N (qL N) (qU N) eL eU
  have lower : S - ε < realPartialSum a n :=
    hlo.trans_le ((sub_le_sub_left (mul_le_mul_of_nonneg_left heL hM) _).trans sl)
  have upper : realPartialSum a n < S + ε :=
    (su.trans (add_le_add_right (mul_le_mul_of_nonneg_left heU hM) _)).trans_lt hhi
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end FourVolumes.AN01
