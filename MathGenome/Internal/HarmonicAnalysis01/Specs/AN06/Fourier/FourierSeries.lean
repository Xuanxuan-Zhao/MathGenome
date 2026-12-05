import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.TorusBasis
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.FejerRecovery

/-! Fourier series, Parseval, and Fejér recovery on the product torus. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace AN06.Fourier.FourierSeriesSpec

open TorusSpec TorusBasisSpec TorusNormalizationSpec

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The Hilbert basis of positive-phase modes for normalized Haar measure.
Its coordinates are the Fourier coefficients defined by the negative-phase integral. -/
def FourierSeriesAtPeriod (T : ℝ) (d : ℕ) [Fact (0 < T)] : Prop :=
  IsProbabilityMeasure (haar T d) ∧
  (∀ (k : Frequency d) (x : Fin d → ℝ),
    mode T d k (torusQuotient T d x) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (↑(∑ j, (k j : ℝ) * x j) : ℂ) / T)) ∧
  (∃ b : HilbertBasis (Frequency d) ℂ (Lp ℂ 2 (haar T d)),
    (∀ k, b k = modeL2 T d k) ∧
    ∀ (f : Lp ℂ 2 (haar T d)) (k : Frequency d), b.repr f k = coefficient T d f k) ∧
  (∀ f : Lp ℂ 2 (haar T d),
    HasSum (fun k : Frequency d => coefficient T d f k • modeL2 T d k) f ∧
    HasSum (fun k : Frequency d => ‖coefficient T d f k‖ ^ 2) (‖f‖ ^ 2)) ∧
  (∀ f g : C(Torus T d, ℂ),
    (∀ k, coefficient T d f k = coefficient T d g k) → f = g)

/-- Mass, polynomial convolution, and convergence of the Fejér means at a given period. -/
def FejerRecoveryAtPeriod (T : ℝ) (d : ℕ) [Fact (0 < T)]
    (K : ℕ → Torus T d → ℂ) : Prop :=
  (∀ N, (∫ x, K N x ∂haar T d) = 1) ∧
  (∀ (N : ℕ) (f : Torus T d → ℂ), Integrable f (haar T d) →
    (∀ x, Integrable (fun y => f (x - y) * K N y) (haar T d)) ∧
    ∃ P : C(Torus T d, ℂ), P ∈ trigPolynomials T d ∧
      ∀ x, P x = convolution T d f (K N) x) ∧
  (∀ f : C(Torus T d, ℂ),
    TendstoUniformly (fun N => convolution T d f (K N)) f atTop) ∧
  (∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ∞ →
    ∀ (f : Torus T d → ℂ), MemLp f p (haar T d) →
    (∀ N, MemLp (convolution T d f (K N)) p (haar T d)) ∧
    Tendsto (fun N => eLpNorm (fun x => convolution T d f (K N) x - f x) p (haar T d))
      atTop (𝓝 0))

/-- The period-one theorem with the norm-square Fejér kernel and its coordinate product. -/
def FourierSeries : Prop :=
  FejerKernelSpec.FejerKernelMass ∧
  ∀ (d : ℕ), 1 ≤ d →
    FourierSeriesAtPeriod 1 d ∧ FejerRecoveryAtPeriod 1 d (FejerKernelSpec.fejerProduct d)

/-- The positive-period theorem, with division by `T` and density `T⁻ᵈ` on the cube. -/
def PeriodFourierSeries : Prop :=
  ∀ (T : ℝ) (d : ℕ) [Fact (0 < T)], 1 ≤ d →
    FourierSeriesAtPeriod T d ∧
    FejerRecoveryAtPeriod T d (FejerRecoverySpec.periodFejerProduct T d) ∧
    (∀ x : Fin d → ℝ,
      rescale T 1 d (torusQuotient T d x) = torusQuotient 1 d (fun j => x j / T)) ∧
    MeasurePreserving (rescale T 1 d) (haar T d) (haar 1 d) ∧
    (∀ (f : Torus 1 d → ℂ) (k : Frequency d),
      coefficient T d (f ∘ rescale T 1 d) k = coefficient 1 d f k) ∧
    (∀ a : Fin d → ℝ, MeasurePreserving (torusQuotient T d)
      (ENNReal.ofReal ((T ^ d)⁻¹) • volume.restrict (fundamentalCube T d a)) (haar T d)) ∧
    (∀ (a : Fin d → ℝ) (f : Torus T d → ℂ), Integrable f (haar T d) →
      (∫ x, f x ∂haar T d) =
        (T ^ d)⁻¹ • ∫ x in fundamentalCube T d a, f (torusQuotient T d x))

end AN06.Fourier.FourierSeriesSpec
