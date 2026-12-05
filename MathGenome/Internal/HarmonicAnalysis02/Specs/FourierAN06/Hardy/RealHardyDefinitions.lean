import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.PartIV.HardyFixedMaximal
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Euclidean
import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.Cubes
import Mathlib.Analysis.Distribution.TemperedDistribution

/-! The distributional grand maximal and cube atomic models in Chapter 14. -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace Specs.FourierAN06.Hardy.RealHardyDefinitions

abbrev Euclidean := Specs.AN06.Fourier.Euclidean
abbrev Schwartz (d : ℕ) := SchwartzMap (Euclidean d) ℂ
abbrev Tempered (d : ℕ) := TemperedDistribution (Euclidean d) ℂ
abbrev Scale := ExpandedFA.PartIV.HardyMaximalSpec.Scale

variable {d : ℕ}

/-- The source pairing is linear in the distribution and conjugate-linear in the test. -/
def pairing (f : Tempered d) (v : Schwartz d) : ℂ :=
  f (v.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ))

/-- In scalar-linear distribution notation this uses the kernel itself as the test. -/
def convolve (φ : Schwartz d) (f : Tempered d) (t : Scale) (x : Euclidean d) : ℂ :=
  f (ExpandedFA.PartIV.HardyFixedMaximalSpec.kernelTest φ t x)

/-- The number of moments required for the Hardy exponent `p`. -/
def cancellationOrder (d : ℕ) (p : ℝ) : ℕ :=
  ⌊(d : ℝ) * (1 / p - 1)⌋₊

def Admissible (d : ℕ) (p : ℝ) (N : ℕ) : Prop :=
  0 < d ∧ 0 < p ∧ p ≤ 1 ∧ cancellationOrder d p + 1 ≤ N

/-- Compactly supported smooth tests, realized as Schwartz functions. -/
def GrandTest (d N : ℕ) : Type :=
  {θ : Schwartz d // ExpandedFA.PartIV.HardyMaximalSpec.IsTest N (θ : Euclidean d → ℂ)}

/-- The strict cone condition includes every center within distance `t` of `x`. -/
def grandMaximal (N : ℕ) (f : Tempered d) (x : Euclidean d) : ℝ≥0∞ :=
  ⨆ (θ : GrandTest d N) (t : Scale) (y : Euclidean d) (_ : dist x y < t.val),
    ‖convolve θ.val f t y‖ₑ

def hardyENorm (p : ℝ) (N : ℕ) (f : Tempered d) : ℝ≥0∞ :=
  (∫⁻ x, grandMaximal N f x ^ p ∂volume) ^ p⁻¹

def IsHardy (p : ℝ) (N : ℕ) (f : Tempered d) : Prop :=
  hardyENorm p N f < ⊤

def monomial (α : Fin d → ℕ) (x : Euclidean d) : ℂ :=
  ∏ i, (x i : ℂ) ^ α i

def HasVanishingMoments (m : ℕ) (a : Euclidean d → ℂ) : Prop :=
  ∀ α : Fin d → ℕ, (∑ i, α i) ≤ m → (∫ x, monomial α x * a x ∂volume) = 0

/-- A cube atom as a function with an a.e. support condition and a Lebesgue size bound. -/
def IsAtom (p : ℝ) (r : ℝ≥0∞) (m : ℕ) (I : AN06.Geometry.Cube d)
    (a : Euclidean d → ℂ) : Prop :=
  (r = 2 ∨ r = ⊤) ∧
    (∀ᵐ x ∂volume, x ∉ AN06.Geometry.cubeSet I → a x = 0) ∧
    MemLp a r volume ∧
    eLpNorm a r volume ≤ (volume (AN06.Geometry.cubeSet I)) ^ ((r⁻¹).toReal - p⁻¹) ∧
    HasVanishingMoments m a

/-- The ordinary complex-linear embedding of an integrable function. -/
def ofIntegrable (a : Euclidean d → ℂ) (ha : Integrable a volume) : Tempered d :=
  letI : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  MeasureTheory.Lp.toTemperedDistribution (p := 1) (μ := volume) (ha.toL1 a)

/-- Convergence of the partial sums on every Schwartz test. -/
def DistributionalSum (c : ℕ → ℂ) (a : ℕ → Euclidean d → ℂ) (f : Tempered d) : Prop :=
  ∀ v : Schwartz d,
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, c j * (∫ x, v x * a j x ∂volume))
      atTop (𝓝 (f v))

def coefficientPSum (p : ℝ) (c : ℕ → ℂ) : ℝ≥0∞ :=
  ∑' j, ‖c j‖ₑ ^ p

def IsAtomicExpansion (p : ℝ) (r : ℝ≥0∞) (m : ℕ) (c : ℕ → ℂ)
    (a : ℕ → Euclidean d → ℂ) (f : Tempered d) : Prop :=
  (∀ j, ∃ I : AN06.Geometry.Cube d, IsAtom p r m I (a j)) ∧
    coefficientPSum p c < ⊤ ∧ DistributionalSum c a f

/-- The infimum over representations with finite coefficient p-sum. -/
def atomicENorm (p : ℝ) (r : ℝ≥0∞) (m : ℕ) (f : Tempered d) : ℝ≥0∞ :=
  ⨅ (c : ℕ → ℂ) (a : ℕ → Euclidean d → ℂ) (_ : IsAtomicExpansion p r m c a f),
    coefficientPSum p c ^ p⁻¹

/-- The coordinates of the translated, reflected and dilated kernel test. -/
def KernelTestApply : Prop :=
  ∀ {d : ℕ} (φ : Schwartz d) (t : Scale) (x z : Euclidean d),
    ExpandedFA.PartIV.HardyFixedMaximalSpec.kernelTest φ t x z =
      (t.val ^ d)⁻¹ • φ (t.val⁻¹ • (x - z))

/-- Every smooth compact test of the specified class occurs in the Schwartz realization. -/
def GrandTestRepresentable : Prop :=
  ∀ {d N : ℕ} {θ : Euclidean d → ℂ},
    ExpandedFA.PartIV.HardyMaximalSpec.IsTest N θ →
    ∃ v : GrandTest d N, (v.val : Euclidean d → ℂ) = θ

/-- Strict superlevels are unions of balls centered at the contributing evaluations. -/
def GrandMaximalSuperlevel : Prop :=
  ∀ {d : ℕ} (N : ℕ) (f : Tempered d) (s : ℝ≥0∞),
    {x | s < grandMaximal N f x} =
      ⋃ (θ : GrandTest d N) (t : Scale) (y : Euclidean d)
        (_ : s < ‖convolve θ.val f t y‖ₑ), Metric.ball y t.val

def GrandMaximalMeasurable : Prop :=
  ∀ {d : ℕ} (N : ℕ) (f : Tempered d), Measurable (grandMaximal N f)

def OfIntegrableApply : Prop :=
  ∀ {d : ℕ} {a : Euclidean d → ℂ} (ha : Integrable a volume) (v : Schwartz d),
    ofIntegrable a ha v = ∫ x, v x * a x ∂volume

def AtomIntegrable : Prop :=
  ∀ {d : ℕ} {p : ℝ} {r : ℝ≥0∞} {m : ℕ} {I : AN06.Geometry.Cube d}
    {a : Euclidean d → ℂ}, IsAtom p r m I a → Integrable a volume

def AtomMomentIntegrable : Prop :=
  ∀ {d : ℕ} {p : ℝ} {r : ℝ≥0∞} {m : ℕ} {I : AN06.Geometry.Cube d}
    {a : Euclidean d → ℂ}, IsAtom p r m I a → ∀ α : Fin d → ℕ,
      Integrable (fun x => monomial α x * a x) volume

/-- The formulation by integrals agrees with convergence of the embedded partial sums. -/
def DistributionalSumIff : Prop :=
  ∀ {d : ℕ} (c : ℕ → ℂ) (a : ℕ → Euclidean d → ℂ)
    (ha : ∀ j, Integrable (a j) volume) (f : Tempered d),
    DistributionalSum c a f ↔
      Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, c j • ofIntegrable (a j) (ha j))
        atTop (𝓝 f)

/-! Expected types of the shared definitions. -/

def SchwartzType := ℕ → Type
def TemperedType := ℕ → Type
def ScaleType := Type
def PairingType := ∀ {d : ℕ}, Tempered d → Schwartz d → ℂ
def ConvolveType := ∀ {d : ℕ}, Schwartz d → Tempered d → Scale → Euclidean d → ℂ
def CancellationOrderType := ℕ → ℝ → ℕ
def AdmissibleType := ℕ → ℝ → ℕ → Prop
def GrandTestType := ℕ → ℕ → Type
def GrandMaximalType := ∀ {d : ℕ}, ℕ → Tempered d → Euclidean d → ℝ≥0∞
def HardyENormType := ∀ {d : ℕ}, ℝ → ℕ → Tempered d → ℝ≥0∞
def IsHardyType := ∀ {d : ℕ}, ℝ → ℕ → Tempered d → Prop
def MonomialType := ∀ {d : ℕ}, (Fin d → ℕ) → Euclidean d → ℂ
def HasVanishingMomentsType := ∀ {d : ℕ}, ℕ → (Euclidean d → ℂ) → Prop
def IsAtomType :=
  ∀ {d : ℕ}, ℝ → ℝ≥0∞ → ℕ → AN06.Geometry.Cube d → (Euclidean d → ℂ) → Prop
def OfIntegrableType :=
  ∀ {d : ℕ} (a : Euclidean d → ℂ), Integrable a volume → Tempered d
def DistributionalSumType :=
  ∀ {d : ℕ}, (ℕ → ℂ) → (ℕ → Euclidean d → ℂ) → Tempered d → Prop
def CoefficientPSumType := ℝ → (ℕ → ℂ) → ℝ≥0∞
def IsAtomicExpansionType :=
  ∀ {d : ℕ}, ℝ → ℝ≥0∞ → ℕ → (ℕ → ℂ) → (ℕ → Euclidean d → ℂ) → Tempered d → Prop
def AtomicENormType := ∀ {d : ℕ}, ℝ → ℝ≥0∞ → ℕ → Tempered d → ℝ≥0∞

end Specs.FourierAN06.Hardy.RealHardyDefinitions
