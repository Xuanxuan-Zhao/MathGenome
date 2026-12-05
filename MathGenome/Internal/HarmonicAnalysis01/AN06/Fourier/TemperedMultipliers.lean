import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.Euclidean
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.TemperedMultipliers

/-!
# Tempered Fourier multipliers

Continuous distributional operators on the pointwise dual, and regular
representatives defined by bilinear integration against Schwartz tests.
-/

open MeasureTheory
open scoped ENNReal Topology

namespace AN06.Fourier.Tempered

noncomputable section

abbrev Distribution (d : ℕ) := Specs.AN06.Fourier.Tempered.Distribution d

/-- The negative-phase transform on the pointwise dual, with positive-phase inverse. -/
abbrev fourier (d : ℕ) : Distribution d ≃L[ℂ] Distribution d :=
  Specs.AN06.Fourier.Tempered.fourier d

/-- Multiplication by a smooth temperate symbol, transposed from the test space. -/
abbrev multiply {d : ℕ} (m : Euclidean d → ℂ) : Distribution d →L[ℂ] Distribution d :=
  Specs.AN06.Fourier.Tempered.multiply m

/-- The Fourier multiplier of a smooth temperate symbol. -/
abbrev multiplier {d : ℕ} (m : Euclidean d → ℂ) : Distribution d →L[ℂ] Distribution d :=
  Specs.AN06.Fourier.Tempered.multiplier m

/-- The continuous regular embedding for every exponent from one to infinity. -/
abbrev regularLp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Lp ℂ p (volume : Measure (Euclidean d)) →L[ℂ] Distribution d :=
  Specs.AN06.Fourier.Tempered.regularLp

/-- A distribution belongs to Lᵖ when it is represented by an Lᵖ class. -/
abbrev HasLpRepresentative {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Distribution d) : Prop :=
  Specs.AN06.Fourier.Tempered.HasLpRepresentative p u

/-- The distribution induced by a smooth function whose derivatives have polynomial growth. -/
abbrev regularFunction {d : ℕ} {f : Euclidean d → ℂ} (hf : f.HasTemperateGrowth) : Distribution d :=
  Specs.AN06.Fourier.Tempered.regularFunction hf

/-- The distributional Laplacian as a continuous linear map. -/
abbrev laplacian (d : ℕ) : Distribution d →L[ℂ] Distribution d :=
  Specs.AN06.Fourier.Tempered.laplacian d

variable {d : ℕ}

theorem tendsto_iff {ι : Type*} {l : Filter ι} {u : ι → Distribution d} {v : Distribution d} :
    Filter.Tendsto u l (𝓝 v) ↔
      ∀ φ : Schwartz d, Filter.Tendsto (fun i => u i φ) l (𝓝 (v φ)) :=
  PointwiseConvergenceCLM.tendsto_iff_forall_tendsto

@[simp]
theorem fourier_apply (u : Distribution d) (φ : Schwartz d) :
    fourier d u φ = u (schwartzFourier d φ) :=
  TemperedDistribution.fourier_apply u φ

@[simp]
theorem fourierInv_apply (u : Distribution d) (φ : Schwartz d) :
    (fourier d).symm u φ = u ((schwartzFourier d).symm φ) :=
  TemperedDistribution.fourierInv_apply u φ

@[simp]
theorem multiply_apply (m : Euclidean d → ℂ) (u : Distribution d) (φ : Schwartz d) :
    multiply m u φ = u (SchwartzMap.smulLeftCLM ℂ m φ) :=
  TemperedDistribution.smulLeftCLM_apply_apply m u φ

theorem schwartzMultiply_apply {m : Euclidean d → ℂ} (hm : m.HasTemperateGrowth)
    (φ : Schwartz d) (x : Euclidean d) :
    SchwartzMap.smulLeftCLM ℂ m φ x = m x * φ x :=
  SchwartzMap.smulLeftCLM_apply_apply hm φ x

theorem multiplier_apply (m : Euclidean d → ℂ) (u : Distribution d) :
    multiplier m u = (fourier d).symm (multiply m (fourier d u)) :=
  TemperedDistribution.fourierMultiplierCLM_apply m u

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

@[simp]
theorem regularLp_apply (f : Lp ℂ p (volume : Measure (Euclidean d))) (φ : Schwartz d) :
    regularLp f φ = ∫ x, φ x * f x ∂volume :=
  Lp.toTemperedDistribution_apply f φ

theorem regularLp_injective : Function.Injective (regularLp (d := d) (p := p)) :=
  LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot

theorem hasLpRepresentative_iff_existsUnique (u : Distribution d) :
    HasLpRepresentative p u ↔ ∃! f : Lp ℂ p (volume : Measure (Euclidean d)), regularLp f = u := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, hf, fun g hg => regularLp_injective (hg.trans hf.symm)⟩
  · rintro ⟨f, hf, _⟩
    exact ⟨f, hf⟩

@[simp]
theorem regularFunction_apply {f : Euclidean d → ℂ} (hf : f.HasTemperateGrowth)
    (φ : Schwartz d) :
    regularFunction hf φ = ∫ x, φ x * f x ∂volume :=
  hf.toTemperedDistribution_apply volume φ

theorem regularLp_eq_iff (f : Lp ℂ p (volume : Measure (Euclidean d))) (u : Distribution d) :
    regularLp f = u ↔ ∀ φ : Schwartz d, (∫ x, φ x * f x ∂volume) = u φ := by
  constructor
  · intro h φ
    rw [← regularLp_apply, h]
  · intro h
    exact DFunLike.ext _ _ (fun φ => (regularLp_apply f φ).trans (h φ))

theorem regularFunction_eq_iff {f : Euclidean d → ℂ} (hf : f.HasTemperateGrowth)
    (u : Distribution d) :
    regularFunction hf = u ↔ ∀ φ : Schwartz d, (∫ x, φ x * f x ∂volume) = u φ := by
  constructor
  · intro h φ
    rw [← regularFunction_apply hf, h]
  · intro h
    exact DFunLike.ext _ _ (fun φ => (regularFunction_apply hf φ).trans (h φ))

@[simp]
theorem regularLp_toLp (f : Schwartz d) : regularLp (f.toLp p volume) = (f : Distribution d) :=
  Lp.toTemperedDistribution_toLp_eq f

open Laplacian in
theorem laplacian_apply (u : Distribution d) (φ : Schwartz d) :
    laplacian d u φ = u (Δ φ) := by
  change LineDeriv.laplacianCLM ℂ (Euclidean d) (Distribution d) u φ = _
  rw [TemperedDistribution.laplacianCLM_apply, TemperedDistribution.laplacian_apply_apply]

open Laplacian in
theorem laplacian_eq_multiplier (u : Distribution d) :
    laplacian d u = -(2 * (Real.pi : ℂ)) ^ 2 •
      multiplier (fun ξ : Euclidean d => Complex.ofReal (‖ξ‖ ^ 2)) u := by
  calc
    laplacian d u = Δ u := TemperedDistribution.laplacianCLM_apply u
    _ = (-(2 * Real.pi) ^ 2 : ℝ) •
          multiplier (fun ξ : Euclidean d => Complex.ofReal (‖ξ‖ ^ 2)) u :=
      TemperedDistribution.laplacian_eq_fourierMultiplierCLM u
    _ = _ := by
      apply DFunLike.ext
      intro φ
      let z : ℂ := multiplier (fun ξ : Euclidean d => Complex.ofReal (‖ξ‖ ^ 2)) u φ
      change (-(2 * Real.pi) ^ 2 : ℝ) • z = -(2 * (Real.pi : ℂ)) ^ 2 • z
      calc
        _ = (↑(-(2 * Real.pi) ^ 2 : ℝ) : ℂ) • z :=
          (Complex.coe_smul (-(2 * Real.pi) ^ 2) z).symm
        _ = _ := by simp

end

end AN06.Fourier.Tempered
