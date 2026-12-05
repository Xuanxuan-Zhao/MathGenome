import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.TemperedMultipliers
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.DyadicPieces
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # Dyadic pieces and the Besov and Triebel–Lizorkin expressions -/

open MeasureTheory
open scoped ENNReal Topology

namespace AN06.FunctionSpaces

open AN06.Fourier

noncomputable section

abbrev DyadicCutoff (d : ℕ) := Specs.AN06.FunctionSpaces.DyadicCutoff d

abbrev dyadicSymbol := @Specs.AN06.FunctionSpaces.dyadicSymbol
abbrev dyadicSymbolSchwartz := @Specs.AN06.FunctionSpaces.dyadicSymbolSchwartz
abbrev dyadicPiece := @Specs.AN06.FunctionSpaces.dyadicPiece
abbrev dyadicTest := @Specs.AN06.FunctionSpaces.dyadicTest
abbrev dyadicPieceFun := @Specs.AN06.FunctionSpaces.dyadicPieceFun
abbrev besovSequence := @Specs.AN06.FunctionSpaces.besovSequence
abbrev besovNorm := @Specs.AN06.FunctionSpaces.besovNorm
abbrev triebelLizorkinSquare := @Specs.AN06.FunctionSpaces.triebelLizorkinSquare
abbrev triebelLizorkinNorm := @Specs.AN06.FunctionSpaces.triebelLizorkinNorm
abbrev Besov := @Specs.AN06.FunctionSpaces.Besov
abbrev TriebelLizorkin := @Specs.AN06.FunctionSpaces.TriebelLizorkin

theorem cutoff_nonempty (d : ℕ) : Nonempty (DyadicCutoff d) := by
  let χ : ContDiffBump (0 : Euclidean d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨⟨χ, χ.contDiff, χ.hasCompactSupport, χ.neg, ?_, ?_⟩⟩
  · intro ξ hξ
    apply χ.one_of_mem_closedBall
    simpa [χ, Metric.mem_closedBall, dist_zero_right] using hξ
  · intro ξ hξ
    apply χ.zero_of_le_dist
    simpa [χ, dist_zero_right] using hξ

variable {d : ℕ}

@[simp]
theorem dyadicSymbol_zero (χ : DyadicCutoff d) (ξ : Euclidean d) :
    dyadicSymbol χ 0 ξ = χ ξ := rfl

theorem dyadicSymbol_succ (χ : DyadicCutoff d) (k : ℕ) (ξ : Euclidean d) :
    dyadicSymbol χ (k + 1) ξ =
      χ (((2 : ℝ) ^ (k + 1))⁻¹ • ξ) - χ (((2 : ℝ) ^ k)⁻¹ • ξ) := rfl

theorem dyadicSymbol_smooth (χ : DyadicCutoff d) (j : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (dyadicSymbol χ j) :=
  Specs.AN06.FunctionSpaces.dyadicSymbol_smooth χ j

theorem dyadicSymbol_compactSupport (χ : DyadicCutoff d) (j : ℕ) :
    HasCompactSupport (dyadicSymbol χ j) :=
  Specs.AN06.FunctionSpaces.dyadicSymbol_compactSupport χ j

theorem dyadicSymbol_temperate (χ : DyadicCutoff d) (j : ℕ) :
    (fun ξ => (dyadicSymbol χ j ξ : ℂ)).HasTemperateGrowth :=
  (dyadicSymbolSchwartz χ j).hasTemperateGrowth

@[simp]
theorem dyadicSymbolSchwartz_apply (χ : DyadicCutoff d) (j : ℕ) (ξ : Euclidean d) :
    dyadicSymbolSchwartz χ j ξ = (dyadicSymbol χ j ξ : ℂ) := rfl

@[simp]
theorem dyadicTest_apply (χ : DyadicCutoff d) (j : ℕ) (x ξ : Euclidean d) :
    dyadicTest χ j x ξ =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (dot x ξ : ℝ)) * (dyadicSymbol χ j ξ : ℂ) :=
  rfl

theorem dyadicPiece_apply (χ : DyadicCutoff d) (j : ℕ) (f : Tempered.Distribution d) :
    dyadicPiece χ j f = (Tempered.fourier d).symm
      (Tempered.multiply (fun ξ => (dyadicSymbol χ j ξ : ℂ)) (Tempered.fourier d f)) :=
  Tempered.multiplier_apply _ f

private theorem continuous_dyadicTest_deriv (χ : DyadicCutoff d) (j n : ℕ) :
    Continuous fun z : Euclidean d × Euclidean d =>
      iteratedFDeriv ℝ n (dyadicTest χ j z.1 : Euclidean d → ℂ) z.2 := by
  let E := Euclidean d
  let g (z : E × E) : ℂ :=
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (dot z.1 z.2 : ℝ)) *
      (dyadicSymbol χ j z.2 : ℂ)
  have hphase : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : E × E => dot z.1 z.2) :=
    contDiff_fst.inner ℝ contDiff_snd
  have hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hphase)).cexp.mul
      (Complex.ofRealCLM.contDiff.comp ((dyadicSymbol_smooth χ j).comp contDiff_snd))
  let L := ContinuousLinearMap.inr ℝ E E
  have hn : (n : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hfamily (x : E) :
      (dyadicTest χ j x : E → ℂ) = (fun w : E × E => g ((x, 0) + w)) ∘ L := by
    funext ξ
    simp only [Function.comp_apply, L, ContinuousLinearMap.inr_apply, Prod.mk_add_mk,
      add_zero, zero_add, g, dyadicTest_apply]
  have hshift (x : E) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun w : E × E => g ((x, 0) + w)) :=
    hg.comp (contDiff_const.add contDiff_id)
  -- Restrict the full derivative along the affine inclusion of the frequency variable.
  have hcomp (z : E × E) :
      iteratedFDeriv ℝ n (dyadicTest χ j z.1 : E → ℂ) z.2 =
        (iteratedFDeriv ℝ n g z).compContinuousLinearMap (fun _ => L) := by
    rw [hfamily, L.iteratedFDeriv_comp_right (hshift z.1) z.2 hn,
      iteratedFDeriv_comp_add_left]
    simp only [L, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add, Prod.eta]
  let restrictDeriv := ContinuousMultilinearMap.compContinuousLinearMapL
    (F := ℂ) (fun _ : Fin n => L)
  exact (restrictDeriv.continuous.comp (hg.continuous_iteratedFDeriv hn)).congr
    (fun z => (hcomp z).symm)

private theorem dyadicTest_tsupport_subset (χ : DyadicCutoff d) (j : ℕ) (x : Euclidean d) :
    tsupport (dyadicTest χ j x : Euclidean d → ℂ) ⊆ tsupport (dyadicSymbol χ j) := by
  apply closure_mono
  intro ξ hξ
  rw [Function.mem_support] at hξ ⊢
  intro h
  exact hξ (by simp only [dyadicTest_apply, h, Complex.ofReal_zero, mul_zero])

/-- The frequency tests vary continuously in the Schwartz topology. -/
theorem continuous_dyadicTest (χ : DyadicCutoff d) (j : ℕ) :
    Continuous (dyadicTest χ j) := by
  let E := Euclidean d
  let K := tsupport (dyadicSymbol χ j)
  have hK : IsCompact K := dyadicSymbol_compactSupport χ j
  rw [continuous_iff_continuousAt]
  intro x₀
  apply (schwartz_withSeminorms ℝ E ℂ).tendsto_nhds (dyadicTest χ j) (dyadicTest χ j x₀) |>.mpr
  rintro ⟨k, n⟩ ε hε
  let a (z : E × E) := iteratedFDeriv ℝ n (dyadicTest χ j z.1 : E → ℂ) z.2
  have hbound : Continuous fun z : E × E => ‖z.2‖ ^ k * ‖a z - a (x₀, z.2)‖ :=
    (continuous_snd.norm.pow _).mul
      ((continuous_dyadicTest_deriv χ j n).sub
        ((continuous_dyadicTest_deriv χ j n).comp (continuous_const.prodMk continuous_snd))).norm
  -- A single neighborhood suffices for the bound on the common compact support.
  have hevent : ∀ᶠ x in 𝓝 x₀, ∀ ξ ∈ K, ‖ξ‖ ^ k * ‖a (x, ξ) - a (x₀, ξ)‖ < ε / 2 :=
    hK.eventually_forall_of_forall_eventually fun ξ _ =>
      hbound.continuousAt.eventually_lt continuousAt_const (by simpa using half_pos hε)
  filter_upwards [hevent] with x hx
  rw [SchwartzMap.schwartzSeminormFamily_apply]
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n _ (half_pos hε).le ?_) (half_lt_self hε)
  intro ξ
  change ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ n
    ((dyadicTest χ j x : E → ℂ) - (dyadicTest χ j x₀ : E → ℂ)) ξ‖ ≤ ε / 2
  rw [iteratedFDeriv_sub (by exact (dyadicTest χ j x).smooth _) (by exact (dyadicTest χ j x₀).smooth _)]
  by_cases hξ : ξ ∈ K
  · exact (hx ξ hξ).le
  · have hzero (t : E) : a (t, ξ) = 0 :=
      Function.notMem_support.mp fun h =>
        hξ (dyadicTest_tsupport_subset χ j t (support_iteratedFDeriv_subset n h))
    change ‖ξ‖ ^ k * ‖a (x, ξ) - a (x₀, ξ)‖ ≤ ε / 2
    simp [hzero, (half_pos hε).le]

theorem continuous_dyadicPieceFun (χ : DyadicCutoff d) (j : ℕ) (f : Tempered.Distribution d) :
    Continuous (dyadicPieceFun χ j f) :=
  (Tempered.fourier d f).continuous.comp (continuous_dyadicTest χ j)

theorem measurable_triebelLizorkinSquare (χ : DyadicCutoff d) (s : ℝ)
    (f : Tempered.Distribution d) : Measurable (triebelLizorkinSquare χ s f) := by
  unfold triebelLizorkinSquare Specs.AN06.FunctionSpaces.triebelLizorkinSquare
  apply (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).measurable.comp
  apply Measurable.tsum
  intro j
  exact measurable_const.mul ((continuous_dyadicPieceFun χ j f).enorm.measurable.pow_const 2)

theorem besovNorm_top (χ : DyadicCutoff d) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Tempered.Distribution d) :
    besovNorm χ s p ∞ f = ⨆ j, besovSequence χ s p f j := by
  change eLpNorm (besovSequence χ s p f) ∞ Measure.count = _
  rw [eLpNorm_exponent_top StronglyMeasurable.of_discrete.aestronglyMeasurable,
    eLpNormEssSup_count]
  rfl

theorem besovNorm_finite (χ : DyadicCutoff d) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hq : q < ∞) (f : Tempered.Distribution d) :
    besovNorm χ s p q f = (∑' j, besovSequence χ s p f j ^ q.toReal) ^ (1 / q.toReal) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  change eLpNorm (besovSequence χ s p f) q Measure.count = _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq.ne
    StronglyMeasurable.of_discrete.aestronglyMeasurable, lintegral_count]
  rfl

theorem dyadicPieceLpNorm_top (χ : DyadicCutoff d) (j : ℕ) (f : Tempered.Distribution d) :
    eLpNorm (dyadicPieceFun χ j f) ∞ volume = essSup (fun x => ‖dyadicPieceFun χ j f x‖ₑ) volume :=
  eLpNorm_exponent_top (continuous_dyadicPieceFun χ j f).aestronglyMeasurable

end

end AN06.FunctionSpaces
