import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Torus

/-! Rescaling and fundamental-cube normalization of the product torus. -/

noncomputable section

open MeasureTheory Set

namespace AN06.Fourier.TorusNormalizationSpec

open TorusSpec

section Rescaling

variable (T U : ℝ) (d : ℕ) [Fact (0 < T)] [Fact (0 < U)]

def RescaleType :=
  ∀ (T U : ℝ) (d : ℕ) [Fact (0 < T)] [Fact (0 < U)], Torus T d ≃+ Torus U d

/-- Coordinatewise rescaling of quotient classes from period `T` to period `U`. -/
def rescale : Torus T d ≃+ Torus U d :=
  AddEquiv.piCongrRight fun _ => P102.Periodic.Expected.rescale T U

def RescaleFormula : Prop :=
  ∀ (T U : ℝ) (d : ℕ) [Fact (0 < T)] [Fact (0 < U)] (x : Fin d → ℝ),
    rescale T U d (fun j => (x j : AddCircle T)) =
      fun j => ((U * x j / T : ℝ) : AddCircle U)

def ContinuousRescale : Prop :=
  ∀ (T U : ℝ) (d : ℕ) [Fact (0 < T)] [Fact (0 < U)], Continuous (rescale T U d)

def ContinuousRescaleSymm : Prop :=
  ∀ (T U : ℝ) (d : ℕ) [Fact (0 < T)] [Fact (0 < U)], Continuous (rescale T U d).symm

def RescaleMeasurePreserving : Prop :=
  ∀ (T U : ℝ) (d : ℕ) [Fact (0 < T)] [Fact (0 < U)],
    MeasurePreserving (rescale T U d) (haar T d) (haar U d)

def RescaleMode : Prop :=
  ∀ (T U : ℝ) (d : ℕ) [Fact (0 < T)] [Fact (0 < U)] (k : Frequency d) (x : Torus T d),
    mode U d k (rescale T U d x) = mode T d k x

def RescaleCoefficient : Prop :=
  ∀ (T U : ℝ) (d : ℕ) [Fact (0 < T)] [Fact (0 < U)] (f : Torus U d → ℂ) (k : Frequency d),
    coefficient T d (f ∘ rescale T U d) k = coefficient U d f k

def RescaleConvolution : Prop :=
  ∀ (T U : ℝ) (d : ℕ) [Fact (0 < T)] [Fact (0 < U)]
    (f g : Torus U d → ℂ) (x : Torus T d),
    convolution T d (f ∘ rescale T U d) (g ∘ rescale T U d) x =
      convolution U d f g (rescale T U d x)

end Rescaling

def TorusQuotientType := ∀ (T : ℝ) (d : ℕ), (Fin d → ℝ) → Torus T d

/-- The coordinatewise quotient map from Euclidean space onto the torus. -/
def torusQuotient (T : ℝ) (d : ℕ) (x : Fin d → ℝ) : Torus T d :=
  fun j => (x j : AddCircle T)

def FundamentalCubeType := ℝ → ∀ d : ℕ, (Fin d → ℝ) → Set (Fin d → ℝ)

/-- The product of the half-open intervals `(a j, a j + T]`. -/
def fundamentalCube (T : ℝ) (d : ℕ) (a : Fin d → ℝ) : Set (Fin d → ℝ) :=
  univ.pi fun j => Ioc (a j) (a j + T)

def TorusQuotientMeasurePreserving : Prop :=
  ∀ (T : ℝ) (d : ℕ) [Fact (0 < T)] (a : Fin d → ℝ),
    MeasurePreserving (torusQuotient T d)
      (ENNReal.ofReal ((T ^ d)⁻¹) • volume.restrict (fundamentalCube T d a)) (haar T d)

def IntegrableOnFundamentalCube : Prop :=
  ∀ (T : ℝ) (d : ℕ) [Fact (0 < T)] (a : Fin d → ℝ) (f : Torus T d → ℂ),
    IntegrableOn (f ∘ torusQuotient T d) (fundamentalCube T d a) ↔ Integrable f (haar T d)

def IntegralFundamentalCube : Prop :=
  ∀ (T : ℝ) (d : ℕ) [Fact (0 < T)] (a : Fin d → ℝ) (f : Torus T d → ℂ),
    Integrable f (haar T d) →
    (∫ x, f x ∂haar T d) =
      (T ^ d)⁻¹ • ∫ x in fundamentalCube T d a, f (torusQuotient T d x)

def FundamentalCubeBoundary : Prop :=
  ∀ (T : ℝ) (d : ℕ) (a : Fin d → ℝ) (s : Set (Fin d → ℝ)),
    (univ.pi fun j => Ioo (a j) (a j + T)) ⊆ s →
    s ⊆ (univ.pi fun j => Icc (a j) (a j + T)) →
    volume.restrict s = volume.restrict (fundamentalCube T d a)

end AN06.Fourier.TorusNormalizationSpec
