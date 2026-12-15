import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.TransferWindows
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CommonSpectrum
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.TransferStart
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.TransferIteration
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Atoms

open Filter MeasureTheory Set LocalUniformity

namespace OrdinaryV89.TransferWindows

open SpScaleSpec TransferWindowsSpec

universe u v

private theorem adoptedWidth :
    0 < delta0 ∧ delta0 = 2 * (10 : ℝ) ^ (-8 : ℤ) ∧ delta0 ≤ WidthSpec.delta ∧
      WidthSpec.rho0 delta0 = OrdinaryV89.rho0 := by
  norm_num [delta0, OrdinaryV89.rho0, WidthSpec.delta, WidthSpec.rho0, min_def]

private theorem terminalExponent {T : TerminalParameters}
    (hT : TransferDataSpec.IsAdmissible T) : 10 * T.B₁ + 2 < TransferDataSpec.K T := by
  obtain ⟨_, hC, _, _, _, _, hfirst, hsecond, hB, _, _, _, _⟩ := hT
  have hG : TransferDataSpec.G₀ T.C = 100 * (T.C + 10) := rfl
  change 10 * T.B₁ + 2 < 100 * (T.B + TransferDataSpec.G₀ T.C + T.C + 10)
  linarith

private theorem terminalEnvelope (X : ℝ) (ht : 2 ≤ tStar X) :
    (spectralEnvelope 2 X)⁻¹ ≤ Real.exp (-(tStar X ^ (1 / 4 : ℝ))) / 2 := by
  have hpower : tStar X ^ (1 / 4 : ℝ) ≤ tStar X := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ tStar X)
        (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hgap : tStar X ^ (1 / 4 : ℝ) + 1 ≤ tStar X ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  calc
    _ ≤ Real.exp (-(tStar X ^ (1 / 4 : ℝ)) - 1) := by
      rw [spectralEnvelope, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := by
      rw [sub_eq_add_neg, Real.exp_add, div_eq_mul_inv, Real.exp_neg 1]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]))
        (Real.exp_nonneg _)

theorem spectralWindows_conditional
    (spectrum : OrdinaryV89.CommonSpectrumSpec.commonSpectrumStatement.{u,v}) :
    spectralWindowsStatement.{u,v} := by
  classical
  intro N k dim M basis F hF η₀ hη₀
  have hstruct : StructuralParametersAdmissible (max 1 dim) k delta0 :=
    ⟨le_max_left _ _, hF.1, adoptedWidth.1⟩
  obtain ⟨bg, C, C₁, hbg, hC, hC₁, hspectrum⟩ :=
    spectrum (max 1 dim) k hstruct.1 hstruct.2.1
  have hC' : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hC₁' : (2 : ℝ) ≤ (C₁ : ℝ) + 1 := by
    have : (2 : ℝ) ≤ (C₁ : ℝ) := by exact_mod_cast hC₁
    linarith
  obtain ⟨T, η, hT, hTbg, hTC, hheight, hTb, hfixed, hη, hstart⟩ :=
    TransferStart.initialWeightedTest basis F hF η₀ bg (C : ℝ) ((C₁ : ℝ) + 1)
      hη₀ hbg hC' hC₁'
  refine ⟨T, C, C₁, hT, hTC, hheight, hTbg.symm ▸ hTb, ?_⟩
  intro X H r hscales hd hbias
  let α (j : ℕ) : ArithmeticSequence :=
    if h : ∃ a, DilSpec.DilationHypotheses T.B (X j) (r j) a then h.choose else 0
  have hα : ∀ᶠ j in atTop, DilSpec.DilationHypotheses T.B (X j) (r j) (α j) :=
    hd.mono fun j hj => by
      change ∃ a, DilSpec.DilationHypotheses T.B (X j) (r j) a at hj
      simpa only [α, dite_eq_left hj] using hj.choose_spec
  obtain ⟨m, t, a₀, hsched, _, htest⟩ :=
    hstart X H r hscales (hα.and hbias |>.mono fun _ hj => ⟨hj.1.1, hj.2⟩)
  let F' := AtomSpec.conjugateObservable F
  have hF' : AtomSpec.IsFixedObservable basis F' := Atoms.conjugateFixedObservable basis F hF
  obtain ⟨Y, h, P, ν, hdata, hterminal⟩ :=
    TransferIteration.terminalBias basis F' hF' T hT hfixed X H m t hsched r α a₀
      (η / 2) (by positivity) hα (htest.mono fun _ hj => ⟨hj.1, hj.2.2⟩)
  obtain ⟨hX, hY, _, E, _, hE, hsize⟩ := hdata.2.1
  have hw := hdata.2.2
  have hL : ∀ᶠ j in atTop, 1 < L (X j) :=
    (Real.tendsto_log_atTop.comp hX).eventually_gt_atTop 1
  have hscale : SpecdefSpec.IsTerminalScale atTop T.B₁ X Y h := by
    refine ⟨hX, hY, E, hE, ?_⟩
    filter_upwards [hL, hterminal, hsize] with j hLj hj hhi
    exact ⟨(Real.rpow_le_rpow_of_exponent_le hLj.le (terminalExponent hT).le).trans
      hj.2.1, hhi.2⟩
  have hexponents : T.B₁ ≤ T.B + 1 := by
    have hfirst := hT.2.2.2.2.2.2.1
    have hsecond := hT.2.2.2.2.2.2.2.1
    linarith
  have hr : ∀ᶠ j in atTop, OneBounded (r j) ∧
      SpDivideSpec.PrimeRelation (SpecdefSpec.logPrimeBand (X j) T.b₁ T.B₁) (r j) (α j) := by
    filter_upwards [hL, hα] with j hLj hj
    refine ⟨hj.1, ?_⟩
    intro p hp
    obtain ⟨hprime, _, hpmax⟩ := (mem_completePrimeBand _ _ _).mp hp
    exact hj.2 p hprime (hpmax.trans (Real.rpow_le_rpow_of_exponent_le hLj.le hexponents))
  have ht : ∀ᶠ j in atTop, 2 ≤ tStar (X j) :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp hX))).eventually_ge_atTop 2
  have henvelope : ∀ᶠ j in atTop, (spectralEnvelope 2 (X j))⁻¹ ≤
      ∫ y in Icc ((1 / 2 : ℝ) * Y j) (4 * Y j),
        Loc8Spec.hullCorrelation F' (TransferDataSpec.W T (X j) (P j) (ν j))
          (r j) (Loc8Spec.movingWindow true (Y j) (h j) y) / y := by
    filter_upwards [ht, hterminal] with j htj hj
    apply (terminalEnvelope (X j) htj).trans
    simpa only [LastSpec.TerminalBias, div_eq_mul_inv, one_mul, mul_comm (Y j)] using hj.2.2
  obtain ⟨c, lo, hi, llo, lhi, err, hc, hlo, hhi, hllo, hlhi, herr, hs⟩ :=
    hspectrum (C : ℝ) le_rfl dim (le_max_right _ _) N M basis F' hF'
      X Y h P ν T.aStar T.b₁ T.B₁ T.sStar (some (T.b₂, T.B)) hTb hw hscale r α hr
      true (1 / 2) 4 2 (by norm_num) (by norm_num) (by norm_num) henvelope
  refine ⟨Y, h, P, ν, α, hdata, (hα.and hterminal).mono (fun _ hj => ⟨hj.1, hj.2.2.1⟩),
    c, lo, hi, llo, lhi, err, by linarith, hlo, hhi, hllo, hlhi, herr, ?_⟩
  apply hs.mono
  intro j hj
  unfold LocalUniformity.CommonSpectrumSpec.HasCommonSpectrumReal at hj
  rw [Real.rpow_natCast] at hj
  exact hj

/-- Apply the common-spectrum theorem at `delta0`, whose character test
uses the adopted translated-window estimate. -/
theorem spectralWindows : spectralWindowsStatement.{u,v} :=
  spectralWindows_conditional OrdinaryV89.CommonSpectrum.commonSpectrum

end OrdinaryV89.TransferWindows
