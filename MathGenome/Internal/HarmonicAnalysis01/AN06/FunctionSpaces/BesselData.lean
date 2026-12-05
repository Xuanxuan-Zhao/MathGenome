import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.TemperedMultipliers
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.BesselData

/-! Bessel potentials on tempered distributions in the Fourier convention of AN-06. -/

namespace AN06.FunctionSpaces

open AN06.Fourier

noncomputable section

/-- The symbol `(1 + 4π²‖ξ‖²)^(s/2)` of the Bessel potential of order `s`. -/
abbrev besselSymbol {d : ℕ} (s : ℝ) : Euclidean d → ℂ :=
  Specs.AN06.FunctionSpaces.besselSymbol s

/-- The Bessel potential of real order `s` as a continuous linear operator. -/
abbrev besselPotential {d : ℕ} (s : ℝ) : Tempered.Distribution d →L[ℂ] Tempered.Distribution d :=
  Specs.AN06.FunctionSpaces.besselPotential s

theorem besselSymbol_hasTemperateGrowth (d : ℕ) (s : ℝ) :
    (besselSymbol (d := d) s).HasTemperateGrowth := by
  have hscale : (fun ξ : Euclidean d => (2 * Real.pi) • ξ).HasTemperateGrowth :=
    ((2 * Real.pi) • ContinuousLinearMap.id ℝ (Euclidean d)).hasTemperateGrowth
  have hnorm (ξ : Euclidean d) : ‖(2 * Real.pi) • ξ‖ ^ 2 = 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    ring
  have hg := Complex.hasTemperateGrowth_ofReal.comp
    ((Function.hasTemperateGrowth_one_add_norm_sq_rpow (Euclidean d) (s / 2)).comp hscale)
  convert hg using 1
  funext ξ
  simp only [besselSymbol, Specs.AN06.FunctionSpaces.besselSymbol, Function.comp_apply, hnorm]
  rfl

@[simp]
theorem besselSymbol_zero (d : ℕ) : besselSymbol (d := d) 0 = fun _ => 1 := by
  funext ξ
  simp [besselSymbol, Specs.AN06.FunctionSpaces.besselSymbol]

theorem besselSymbol_mul (d : ℕ) (s t : ℝ) :
    besselSymbol (d := d) s * besselSymbol t = besselSymbol (s + t) := by
  funext ξ
  simp only [Pi.mul_apply, besselSymbol, Specs.AN06.FunctionSpaces.besselSymbol]
  rw [← Complex.ofReal_mul, add_div]
  have hbase : 0 < 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
  exact congrArg Complex.ofReal (Real.rpow_add hbase (s / 2) (t / 2)).symm

/-- The multiplier acts on a distribution by transposing the indicated map on tests. -/
theorem besselPotential_apply_apply {d : ℕ} (s : ℝ) (u : Tempered.Distribution d) (φ : Schwartz d) :
    besselPotential s u φ = u (schwartzFourier d
      (SchwartzMap.smulLeftCLM ℂ (besselSymbol s) ((schwartzFourier d).symm φ))) :=
  TemperedDistribution.fourierMultiplierCLM_apply_apply _ _ _

@[simp]
theorem besselPotential_zero (d : ℕ) :
    besselPotential (d := d) 0 = ContinuousLinearMap.id ℂ (Tempered.Distribution d) := by
  change TemperedDistribution.fourierMultiplierCLM ℂ (besselSymbol (d := d) 0) = _
  rw [besselSymbol_zero, TemperedDistribution.fourierMultiplierCLM_const, one_smul]

theorem besselPotential_comp (d : ℕ) (s t : ℝ) :
    besselPotential (d := d) s ∘L besselPotential t = besselPotential (s + t) := by
  change TemperedDistribution.fourierMultiplierCLM ℂ (besselSymbol (d := d) s) ∘L
      TemperedDistribution.fourierMultiplierCLM ℂ (besselSymbol t) =
    TemperedDistribution.fourierMultiplierCLM ℂ (besselSymbol (s + t))
  rw [TemperedDistribution.fourierMultiplierCLM_compL_fourierMultiplierCLM
    (besselSymbol_hasTemperateGrowth d t) (besselSymbol_hasTemperateGrowth d s),
    besselSymbol_mul, add_comm t s]

end

end AN06.FunctionSpaces
