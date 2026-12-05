import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.CarlesonHunt
import MathGenome.Internal.FourierSobolev.P102.Periodic.Foundation
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.CircleMaximal
/-! Almost-everywhere convergence from the circle maximal inequality and polynomial density. -/

open Filter MeasureTheory
open scoped ENNReal Topology

set_option autoImplicit false

namespace FourierAN06.TimeFrequency

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local notation "𝕋" => AddCircle (1 : ℝ)
local notation "μ" => AddCircle.haarAddCircle (T := (1 : ℝ))
local notation "S" => AN06.Fourier.DirichletSumsSpec.partialSum
local notation "M" => Specs.FourierAN06.TimeFrequency.maximalCirclePartialSum
local notation "P" => P102.Periodic.synthesis 1

private theorem partialSum_sub (N : ℕ) {f g : 𝕋 → ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ) (x : 𝕋) :
    S N (f - g) x = S N f x - S N g x := by
  have hcoeff (k : ℤ) : P102.Periodic.Expected.coefficient 1 (f - g) k =
      P102.Periodic.Expected.coefficient 1 f k - P102.Periodic.Expected.coefficient 1 g k := by
    change P102.Periodic.coefficient 1 (f - g) k =
      P102.Periodic.coefficient 1 f k - P102.Periodic.coefficient 1 g k
    simp only [P102.Periodic.coefficient_eq_fourierCoeff, sub_eq_add_neg]
    rw [fourierCoeff.add hf hg.neg, Pi.add_apply]
    congr 1
    simpa only [neg_one_smul] using fourierCoeff.const_smul g (-1) k
  simp only [AN06.Fourier.DirichletSumsSpec.partialSum, hcoeff, sub_mul, Finset.sum_sub_distrib]

private theorem partialSum_synthesis (c : ℤ →₀ ℂ) :
    ∃ B : ℕ, ∀ N ≥ B, ∀ x : 𝕋, S N (P c) x = P c x := by
  classical
  refine ⟨c.support.sup Int.natAbs, ?_⟩
  intro N hN x
  have hsupport : c.support ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    intro k hk
    have hkN : k.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hk).trans hN
    have hcast : (k.natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast hkN
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcoeff (k : ℤ) : P102.Periodic.Expected.coefficient 1 (P c) k = c k :=
    P102.Periodic.coefficient_synthesis 1 c k
  simp only [AN06.Fourier.DirichletSumsSpec.partialSum, hcoeff]
  have heval : P c x = ∑ k ∈ c.support, c k * fourier k x := by
    simp [P102.Periodic.synthesis, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [heval]
  symm
  exact Finset.sum_subset hsupport (fun k _ hk => by simp [Finsupp.notMem_support_iff.mp hk])

private theorem exists_polynomial_approximants {p : ℝ≥0∞} (hp : 1 ≤ p) (hpfin : p ≠ ∞)
    {f : 𝕋 → ℂ} (hf : MemLp f p μ) :
    ∃ c : ℕ → ℤ →₀ ℂ,
      Tendsto (fun m => eLpNorm (f - ⇑(P (c m))) p μ) atTop (𝓝 0) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  let inclusion := ContinuousMap.toLp p μ ℂ (E := ℂ)
  let synth := inclusion.toLinearMap.comp P
  have hrange : LinearMap.range synth =
      Submodule.span ℂ (Set.range (fourierLp (T := (1 : ℝ)) p)) := by
    change LinearMap.range (inclusion.toLinearMap.comp P) = _
    rw [LinearMap.range_comp, P102.Periodic.synthesis, Finsupp.range_linearCombination,
      Submodule.map_span, ← Set.range_comp]
    rfl
  have hmem : hf.toLp f ∈ closure (Set.range synth) := by
    change hf.toLp f ∈ (LinearMap.range synth).topologicalClosure
    rw [hrange, span_fourierLp_closure_eq_top hpfin]
    exact Submodule.mem_top
  obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.mp hmem
  choose c hc using hq
  refine ⟨c, ?_⟩
  have hconst : Tendsto (fun _ : ℕ => hf.toLp f) atTop (𝓝 (hf.toLp f)) :=
    tendsto_const_nhds
  have hedist : Tendsto (fun m => edist (hf.toLp f) (q m)) atTop (𝓝 0) := by
    simpa only [edist_self] using hconst.edist hlim
  convert hedist using 1
  ext m
  rw [← hc m, Lp.edist_def]
  exact (eLpNorm_congr_ae (hf.coeFn_toLp.sub (ContinuousMap.coeFn_toLp μ (P (c m))))).symm

private theorem ae_tendsto_partialSum_finite
    (hmax : Specs.FourierAN06.TimeFrequency.CircleMaximalBound)
    {p : ℝ≥0∞} (hp : 1 < p) (hpfin : p ≠ ∞)
    {f : 𝕋 → ℂ} (hf : MemLp f p μ) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => S N f x) atTop (𝓝 (f x)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpReal : 1 < p.toReal := by
    rw [← ENNReal.toReal_one, ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpfin]
    exact hp
  obtain ⟨C, _, hC⟩ := hmax p.toReal hpReal
  rw [ENNReal.ofReal_toReal hpfin] at hC
  obtain ⟨c, hc⟩ := exists_polynomial_approximants hp.le hpfin hf
  let g (m : ℕ) : 𝕋 → ℂ := f - ⇑(P (c m))
  have hq (m : ℕ) : MemLp (P (c m)) p μ := (P (c m)).continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hg (m : ℕ) : MemLp (g m) p μ := hf.sub (hq m)
  let error (m : ℕ) : 𝕋 → ℝ≥0∞ := M (g m) + fun x => ‖g m x‖ₑ
  have herror (m : ℕ) : AEMeasurable (error m) μ :=
    (hC (g m) (hg m)).1.aemeasurable.add (hg m).aestronglyMeasurable.enorm
  -- The infimum of all polynomial error bounds has zero Lᵖ seminorm.
  let envelope (x : 𝕋) : ℝ≥0∞ := ⨅ m : ℕ, error m x
  have henv : AEMeasurable envelope μ := AEMeasurable.iInf herror
  have hnorm (m : ℕ) : eLpNorm envelope p μ ≤
      (ENNReal.ofReal C + 1) * eLpNorm (g m) p μ := by
    calc
      eLpNorm envelope p μ ≤ eLpNorm (error m) p μ :=
        eLpNorm_mono_enorm henv.aestronglyMeasurable (fun x => by
          simpa only [enorm_eq_self] using (iInf_le (fun k => error k x) m))
      _ ≤ eLpNorm (M (g m)) p μ + eLpNorm (g m) p μ := by
        rw [← eLpNorm_enorm (g m) (hg m).aestronglyMeasurable]
        exact eLpNorm_add_le hp.le
      _ ≤ (ENNReal.ofReal C + 1) * eLpNorm (g m) p μ := by
        rw [add_mul, one_mul]
        exact add_le_add (hC (g m) (hg m)).2 le_rfl
  have hscaled : Tendsto (fun m => (ENNReal.ofReal C + 1) * eLpNorm (g m) p μ)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hc
      (Or.inr (show ENNReal.ofReal C + 1 ≠ ∞ by simp))
  have hzero : eLpNorm envelope p μ = 0 :=
    le_antisymm (ge_of_tendsto hscaled (Eventually.of_forall hnorm)) zero_le
  filter_upwards [(eLpNorm_eq_zero_iff hp0).mp hzero] with x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall : envelope x < ENNReal.ofReal ε := by
    change envelope x = 0 at hx
    rw [hx]
    exact ENNReal.ofReal_pos.mpr hε
  obtain ⟨m, hm⟩ := iInf_lt_iff.mp hsmall
  obtain ⟨B, hB⟩ := partialSum_synthesis (c m)
  filter_upwards [eventually_ge_atTop B] with N hN
  rw [dist_eq_norm, ← ENNReal.ofReal_lt_ofReal_iff hε, ofReal_norm]
  have hsub : S N f x - f x = S N (g m) x - g m x := by
    change _ = S N (f - ⇑(P (c m))) x - (f x - P (c m) x)
    rw [partialSum_sub N (hf.integrable hp.le) ((hq m).integrable hp.le), hB N hN x]
    abel
  rw [hsub]
  exact enorm_sub_le.trans_lt <|
    (add_le_add (le_iSup (fun n : ℕ => ‖S n (g m) x‖ₑ) N) le_rfl).trans_lt hm

/-- The circle maximal estimate implies the full Carleson–Hunt conclusion. -/
theorem carlesonHunt_conditional :
    Specs.FourierAN06.TimeFrequency.CircleMaximalBound →
      Specs.FourierAN06.TimeFrequency.CarlesonHunt := by
  intro hmax
  refine ⟨hmax, ?_⟩
  intro p hp f hf
  by_cases hpfin : p = ∞
  · subst p
    exact ae_tendsto_partialSum_finite hmax (p := 2) (by norm_num) (by simp)
      (hf.mono_exponent le_top)
  · exact ae_tendsto_partialSum_finite hmax hp hpfin hf

end

end FourierAN06.TimeFrequency

theorem _root_.«FourierAN06».«TimeFrequency».«carlesonHunt» : _root_.«Specs».«FourierAN06».«TimeFrequency».«CarlesonHunt» :=
  @_root_.«FourierAN06».«TimeFrequency».«carlesonHunt_conditional» (@_root_.«FourierAN06».«TimeFrequency».«circleMaximal_bound»)
