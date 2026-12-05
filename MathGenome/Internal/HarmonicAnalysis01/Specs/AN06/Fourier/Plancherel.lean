import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Euclidean

/-! The Plancherel assertions of AN-06, Theorem 1.2, in the common Euclidean
normalization. The canonical operator is already a complex linear isometric
equivalence. Its inner product, extension and compatibility laws are stated below. -/

open MeasureTheory
open scoped ComplexInnerProductSpace

namespace Specs.AN06.Fourier.Plancherel

noncomputable section

def schwartzExtensionType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ f : Schwartz d,
    l2Fourier d (f.toLp 2 volume) = (schwartzFourier d f).toLp 2 volume ∧
    (l2Fourier d).symm (f.toLp 2 volume) = ((schwartzFourier d).symm f).toLp 2 volume

def innerPreservationType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ f g : L2 d,
    ⟪l2Fourier d f, l2Fourier d g⟫ = ⟪f, g⟫

/-- Agreement on the Schwartz classes determines any continuous extension. -/
def uniquenessType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ A : L2 d → L2 d, Continuous A →
    (∀ f : Schwartz d, A (f.toLp 2 volume) = (schwartzFourier d f).toLp 2 volume) →
    A = l2Fourier d

/-- The actual integral transform of any representative in the intersection. -/
def integralCompatibilityType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (f : Euclidean d → ℂ) (hf : MemLp f 2 volume),
    Integrable f volume → (l2Fourier d hf.toLp : Euclidean d → ℂ) =ᵐ[volume] integralFourier f

/-- The unitary inverse has the positive-phase integral formula on the intersection. -/
def inverseIntegralCompatibilityType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (f : Euclidean d → ℂ) (hf : MemLp f 2 volume),
    Integrable f volume →
    ((l2Fourier d).symm hf.toLp : Euclidean d → ℂ) =ᵐ[volume] integralFourierInv f

end

end Specs.AN06.Fourier.Plancherel
