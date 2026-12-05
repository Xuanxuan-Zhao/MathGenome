import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Oscillatory.MihlinImpliesSobolev
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Oscillatory.SobolevSymbolData
import MathGenome.Internal.HarmonicAnalysis01.AN06.Multipliers.WeightedKernels

/-! The integer Sobolev estimate for localized Mihlin symbols. -/

open MeasureTheory Filter
open scoped ENNReal FourierTransform

namespace FourierAN06.Oscillatory.MihlinImpliesSobolev

open AN06.Fourier (Euclidean l2Fourier)
open AN06.Multipliers.Mihlin
  (IsCutoff SymbolBound order annularSymbol inverseKernel inverseKernel_weighted_bounds)
open ExpandedFA.Sobolev.FourierScale (complexWeight weight frequencyWeight)
open FourierAN06.Oscillatory.SobolevSymbolData

private theorem complexWeight_norm_le {d : ℕ} (N : ℕ) (x : Euclidean d) :
    ‖complexWeight (N : ℝ) x‖ ≤ (1 + 2 * Real.pi) ^ N * (1 + ‖x‖) ^ N := by
  have hbase : 0 ≤ frequencyWeight x := by unfold frequencyWeight; positivity
  have hroot : Real.sqrt (frequencyWeight x) ≤ (1 + 2 * Real.pi) * (1 + ‖x‖) := by
    calc
      Real.sqrt (frequencyWeight x) ≤ 1 + 2 * Real.pi * ‖x‖ := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨by positivity, ?_⟩
        unfold frequencyWeight
        nlinarith [mul_nonneg Real.pi_pos.le (norm_nonneg x)]
      _ ≤ _ := by nlinarith [Real.pi_pos, norm_nonneg x]
  rw [complexWeight, Complex.norm_real, weight, Real.norm_of_nonneg (Real.rpow_nonneg hbase _)]
  have hpower : (frequencyWeight x) ^ ((N : ℝ) / 2) =
      Real.sqrt (frequencyWeight x) ^ N := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hbase]
    congr 1
    ring
  rw [hpower, ← mul_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot N

/-- Reflection preserves the comparison norm, and the integral and Plancherel
transforms agree on their common domain. -/
private theorem sobolevENorm_le_inverse_weighted {d : ℕ} (N : ℕ) {a : Euclidean d → ℂ}
    (ha : MemLp a 2 volume) (ha1 : Integrable a)
    (hw : MemLp (fun x => ((1 + ‖x‖) ^ N : ℝ) • 𝓕⁻ a x) 2 volume) :
    sobolevENorm (N : ℝ) (ha.toLp a) ≤
      ENNReal.ofReal ((1 + 2 * Real.pi) ^ N) *
        eLpNorm (fun x => ((1 + ‖x‖) ^ N : ℝ) • 𝓕⁻ a x) 2 volume := by
  let wInv : Euclidean d → ℂ := fun x => ((1 + ‖x‖) ^ N : ℝ) • 𝓕⁻ a x
  have hFwd (x : Euclidean d) : wInv (-x) = ((1 + ‖x‖) ^ N : ℝ) • 𝓕 a x := by
    simp [wInv, Real.fourierInv_eq_fourier_neg]
  have hreflect := eLpNorm_comp_measurePreserving hw.aestronglyMeasurable
    (Measure.measurePreserving_neg (volume : Measure (Euclidean d))) (p := (2 : ℝ≥0∞))
  change eLpNorm (fun x => wInv (-x)) 2 volume = eLpNorm wInv 2 volume at hreflect
  have hFourier : (l2Fourier d (ha.toLp a) : Euclidean d → ℂ) =ᵐ[volume] 𝓕 a :=
    P102.U3.Plancherel.integral_compatibility a ha ha1
  have hweight : Continuous (fun x : Euclidean d => complexWeight (N : ℝ) x) := by
    apply Complex.continuous_ofReal.comp
    have hb : Continuous (fun x : Euclidean d => frequencyWeight x) := by
      unfold frequencyWeight
      fun_prop
    exact hb.rpow_const (fun _ => Or.inr (by positivity))
  rw [sobolevENorm, ← hreflect]
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (hweight.aestronglyMeasurable.mul (Lp.memLp (l2Fourier d (ha.toLp a))).aestronglyMeasurable)
    _ 2
  filter_upwards [hFourier] with x hx
  change ‖complexWeight (N : ℝ) x * l2Fourier d (ha.toLp a) x‖ ≤
    (1 + 2 * Real.pi) ^ N * ‖wInv (-x)‖
  rw [hx, hFwd, norm_mul, norm_smul, Real.norm_of_nonneg (by positivity)]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right (complexWeight_norm_le N x) (norm_nonneg (𝓕 a x))

/-- Classical Mihlin bounds give the full localized Sobolev hypothesis, with
the essential supremum controlled by the order-zero derivative bound. -/
theorem mihlin_implies_sobolev {d : ℕ} (hd : 1 ≤ d) {χ : Euclidean d → ℝ}
    (hχ : IsCutoff χ) :
    (d : ℝ) / 2 < (order d : ℝ) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : Euclidean d → ℂ} {B : ℝ}, SymbolBound m B →
      MemLp m ∞ volume ∧ eLpNormEssSup m volume ≤ ENNReal.ofReal B ∧
      (∀ j : ℤ, localizedSobolevENorm χ m j (order d : ℝ) ≤ ENNReal.ofReal (C * B)) ∧
      symbolSobolevBound χ m (order d : ℝ) ≤ ENNReal.ofReal ((1 + C) * B) ∧
      symbolSobolevBound χ m (order d : ℝ) < ∞ := by
  obtain ⟨K, hK, hkernel⟩ := inverseKernel_weighted_bounds hd hχ
  let D : ℝ := (1 + 2 * Real.pi) ^ order d
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨P102.U3.Mihlin.order_gt_half d, D * K, mul_nonneg hD hK, ?_⟩
  intro m B hm
  have hB : 0 ≤ B := P102.U3.Mihlin.symbol_bound_nonneg hd hm
  have hmeas : Measurable m :=
    measurable_of_continuousOn_compl_singleton 0 hm.1.continuousOn
  have hae : ∀ᵐ x : Euclidean d ∂volume, ‖m x‖ ≤ B := by
    let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hzero : ∀ᵐ x : Euclidean d ∂volume, x ≠ 0 := ae_iff.mpr (by simp)
    exact hzero.mono fun x hx => P102.U3.Mihlin.symbol_norm_le hm x hx
  have hsup := eLpNormEssSup_le_of_ae_bound hae
  have htop : MemLp m ∞ volume := memLp_top_of_bound hmeas.aestronglyMeasurable B hae
  have hlocal (j : ℤ) :
      localizedSobolevENorm χ m j (order d : ℝ) ≤ ENNReal.ofReal (D * K * B) := by
    have ha := annularSymbol_memLp hχ htop j 2
    have ha1 := memLp_one_iff_integrable.mp (annularSymbol_memLp hχ htop j 1)
    obtain ⟨_, hw, _, hle⟩ := hkernel m B hm j
    have hInv :
        eLpNorm (fun x => ((1 + ‖x‖) ^ order d : ℝ) • inverseKernel χ m j x) 2 volume
          ≤ ENNReal.ofReal (K * B) := by
      rw [← ofReal_lpNorm hw]
      exact ENNReal.ofReal_le_ofReal
        ((le_add_of_nonneg_right lpNorm_nonneg).trans hle)
    rw [localizedSobolevENorm_eq χ m j (order d : ℝ) ha]
    calc
      _ ≤ ENNReal.ofReal D *
          eLpNorm (fun x => ((1 + ‖x‖) ^ order d : ℝ) • inverseKernel χ m j x) 2 volume :=
        sobolevENorm_le_inverse_weighted (order d) ha ha1 hw
      _ ≤ ENNReal.ofReal D * ENNReal.ofReal (K * B) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul hD, mul_assoc]
  have htotal : symbolSobolevBound χ m (order d : ℝ) ≤
      ENNReal.ofReal ((1 + D * K) * B) := by
    unfold symbolSobolevBound
    calc
      _ ≤ ENNReal.ofReal B + ENNReal.ofReal (D * K * B) :=
        add_le_add hsup (iSup_le hlocal)
      _ = _ := by rw [← ENNReal.ofReal_add hB (by positivity), add_mul, one_mul]
  exact ⟨htop, hsup, hlocal, htotal, htotal.trans_lt ENNReal.ofReal_lt_top⟩

end FourierAN06.Oscillatory.MihlinImpliesSobolev
