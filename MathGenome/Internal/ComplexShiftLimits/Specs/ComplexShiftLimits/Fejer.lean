import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Normed.Group.AddCircle

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

namespace Specs.ComplexShiftLimits.Fejer

abbrev circleHaar : Measure UnitAddCircle := AddCircle.haarAddCircle

abbrev torusHaar (ι : Type*) [Fintype ι] : Measure (UnitAddTorus ι) :=
  Measure.pi fun _ : ι => circleHaar

def kernelType := ℕ → UnitAddCircle → ℝ

def productType := ∀ {ι : Type*} [Fintype ι], ℕ → UnitAddTorus ι → ℝ

def convolutionType := ∀ {ι : Type*} [Fintype ι],
  ℕ → C(UnitAddTorus ι, ℂ) → UnitAddTorus ι → ℂ

/-- Fejér kernel in turns, with the number of summands as its index. -/
def kernelValue (M : ℕ) (x : UnitAddCircle) : ℝ :=
  (M : ℝ)⁻¹ * ‖∑ j ∈ Finset.range M, fourier (j : ℤ) x‖ ^ 2

def productValue {ι : Type*} [Fintype ι] (M : ℕ) (x : UnitAddTorus ι) : ℝ :=
  ∏ i, kernelValue M (x i)

def convolutionValue {ι : Type*} [Fintype ι] (M : ℕ)
    (f : C(UnitAddTorus ι, ℂ)) (x : UnitAddTorus ι) : ℂ :=
  ∫ y, productValue M y • f (x - y) ∂torusHaar ι

def nonnegative : Prop :=
  ∀ (M : ℕ) (x : UnitAddCircle), 0 ≤ kernelValue M x

def polynomial : Prop :=
  ∀ M : ℕ, ∃ (k : ℕ) (n : Fin k → ℤ) (c : Fin k → ℂ),
    ∀ x : UnitAddCircle, (kernelValue M x : ℂ) = ∑ j, c j * fourier (n j) x

def integralOne : Prop :=
  ∀ M : ℕ, 0 < M → ∫ x, kernelValue M x ∂circleHaar = 1

def concentration : Prop :=
  ∀ U : Set UnitAddCircle, U ∈ 𝓝 0 →
    Tendsto (fun M => ∫ x in Uᶜ, kernelValue M x ∂circleHaar) atTop (𝓝 0)

def convolutionPolynomial : Prop :=
  ∀ {ι : Type*} [Fintype ι] (M : ℕ) (f : C(UnitAddTorus ι, ℂ)),
    ∃ (k : ℕ) (n : Fin k → ι → ℤ) (c : Fin k → ℂ),
      ∀ x, convolutionValue M f x = ∑ j, c j * UnitAddTorus.mFourier (n j) x

def uniformConvergence : Prop :=
  ∀ {ι : Type*} [Fintype ι] (f : C(UnitAddTorus ι, ℂ)),
    TendstoUniformly (fun M => convolutionValue M f) f atTop

def circleApproximation : Prop :=
  ∀ f : C(UnitAddCircle, ℂ),
    let conv (M : ℕ) (x : UnitAddCircle) := ∫ y, kernelValue M y • f (x - y) ∂circleHaar
    TendstoUniformly conv f atTop ∧
      ∀ M : ℕ, ∃ (k : ℕ) (n : Fin k → ℤ) (c : Fin k → ℂ),
        ∀ x : UnitAddCircle, conv M x = ∑ j, c j * fourier (n j) x

end Specs.ComplexShiftLimits.Fejer
