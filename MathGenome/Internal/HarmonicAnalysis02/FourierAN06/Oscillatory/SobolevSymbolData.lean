import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Oscillatory.SobolevSymbolData
import MathGenome.Internal.HarmonicAnalysis01.AN06.Multipliers.MihlinData
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The extended Sobolev size of the localized symbols in AN06-D03-12. -/

open MeasureTheory
open scoped ENNReal

namespace FourierAN06.Oscillatory.SobolevSymbolData

open AN06.Fourier (Euclidean L2 l2Fourier)
open AN06.Multipliers.Mihlin (IsCutoff scale annulus annularSymbol)
open ExpandedFA.Sobolev.FourierScale (complexWeight)

noncomputable section

/-- The extended (L^2) norm after weighting the Plancherel transform. -/
def sobolevENorm {d : ℕ} (s : ℝ) (a : L2 d) : ℝ≥0∞ :=
  eLpNorm (fun x => complexWeight s x * l2Fourier d a x) 2 volume

/-- The extended (H^s) norm of the symbol localized at scale (2^j). -/
def localizedSobolevENorm {d : ℕ} (χ : Euclidean d → ℝ) (m : Euclidean d → ℂ)
    (j : ℤ) (s : ℝ) : ℝ≥0∞ := by
  classical
  exact if ha : MemLp (annularSymbol χ m j) 2 volume then
    sobolevENorm s (ha.toLp (annularSymbol χ m j))
  else ⊤

/-- The total symbol bound (A) in the theorem. -/
def symbolSobolevBound {d : ℕ} (χ : Euclidean d → ℝ) (m : Euclidean d → ℂ)
    (s : ℝ) : ℝ≥0∞ :=
  eLpNormEssSup m volume + ⨆ j : ℤ, localizedSobolevENorm χ m j s

private theorem quasiMeasurePreserving_scale {d : ℕ} (j : ℤ) :
    QuasiMeasurePreserving (fun x : Euclidean d => scale j • x) volume volume :=
  Measure.quasiMeasurePreserving_smul volume (zpow_ne_zero j two_ne_zero)

/-- Every localized symbol is in (L^p) for all exponents. -/
theorem annularSymbol_memLp {d : ℕ} {χ : Euclidean d → ℝ} {m : Euclidean d → ℂ}
    (hχ : IsCutoff χ) (hm : MemLp m ∞ volume) (j : ℤ) (p : ℝ≥0∞) :
    MemLp (annularSymbol χ m j) p volume := by
  have hdilate := quasiMeasurePreserving_scale (d := d) j
  have hmTop : eLpNormEssSup m volume < ⊤ := by
    simpa only [eLpNorm_exponent_top hm.aestronglyMeasurable] using hm.eLpNorm_lt_top
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hmTop
  have hmScaled : MemLp (fun x : Euclidean d => m (scale j • x)) ∞ volume := by
    apply memLp_top_of_bound_enorm (hm.aestronglyMeasurable.comp_quasiMeasurePreserving hdilate) C
    exact (hdilate.ae hC).mono fun _ hx => ENNReal.coe_le_coe.mpr hx
  let η : Euclidean d → ℂ := fun x => (annulus χ x : ℂ)
  have hηContinuous : Continuous η :=
    Complex.continuous_ofReal.comp (hχ.1.continuous.sub
      (hχ.1.continuous.comp (continuous_const_smul (2 : ℝ))))
  have hηCompact : HasCompactSupport η := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Euclidean d) 2) ?_
    intro x hx
    have hx' : 2 < ‖x‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
    have h₂x : 2 ≤ ‖(2 : ℝ) • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    change ((χ x - χ ((2 : ℝ) • x) : ℝ) : ℂ) = 0
    simp [hχ.2.2.2 x hx'.le, hχ.2.2.2 _ h₂x]
  have hη : MemLp η p volume := hηContinuous.memLp_of_hasCompactSupport hηCompact
  exact hmScaled.fun_mul hη

theorem annularSymbol_ae_congr {d : ℕ} (χ : Euclidean d → ℝ) {m n : Euclidean d → ℂ}
    (hmn : m =ᵐ[volume] n) (j : ℤ) :
    annularSymbol χ m j =ᵐ[volume] annularSymbol χ n j := by
  filter_upwards [(quasiMeasurePreserving_scale (d := d) j).ae_eq_comp hmn] with x hx
  exact congrArg (fun z : ℂ => z * (annulus χ x : ℂ)) hx

theorem localizedSobolevENorm_eq {d : ℕ} (χ : Euclidean d → ℝ) (m : Euclidean d → ℂ)
    (j : ℤ) (s : ℝ) (ha : MemLp (annularSymbol χ m j) 2 volume) :
    localizedSobolevENorm χ m j s = sobolevENorm s (ha.toLp (annularSymbol χ m j)) := by
  unfold localizedSobolevENorm
  rw [dite_eq_left ha]

theorem localizedSobolevENorm_congr {d : ℕ} (χ : Euclidean d → ℝ) {m n : Euclidean d → ℂ}
    (hmn : m =ᵐ[volume] n) (j : ℤ) (s : ℝ) :
    localizedSobolevENorm χ m j s = localizedSobolevENorm χ n j s := by
  have h := annularSymbol_ae_congr χ hmn j
  have hLp := memLp_congr_ae (p := 2) h
  by_cases hm : MemLp (annularSymbol χ m j) 2 volume
  · have hn := hLp.mp hm
    rw [localizedSobolevENorm_eq χ m j s hm, localizedSobolevENorm_eq χ n j s hn,
      MemLp.toLp_congr hm hn h]
  · have hn := mt hLp.mpr hm
    simp only [localizedSobolevENorm, dite_eq_right hm, dite_eq_right hn]

theorem symbolSobolevBound_congr {d : ℕ} (χ : Euclidean d → ℝ) {m n : Euclidean d → ℂ}
    (hmn : m =ᵐ[volume] n) (s : ℝ) :
    symbolSobolevBound χ m s = symbolSobolevBound χ n s := by
  have hpieces : (fun j => localizedSobolevENorm χ m j s) =
      (fun j => localizedSobolevENorm χ n j s) :=
    funext fun j => localizedSobolevENorm_congr χ hmn j s
  simp only [symbolSobolevBound, eLpNormEssSup_congr_ae hmn, hpieces]

end

end FourierAN06.Oscillatory.SobolevSymbolData
