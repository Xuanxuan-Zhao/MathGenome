import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.Euclidean
import MathGenome.Internal.FourierSobolev.Specs.P102.U2.CZLp

/-!
# Calderón–Zygmund convolution data

The common L² operator, kernel hypotheses, and extension interfaces for
the Euclidean convolution theorem.
-/

open MeasureTheory Set
open scoped NNReal

namespace AN06.SingularIntegrals

open AN06.Fourier (Euclidean)

noncomputable section

/-- The bounded complex-linear operator on native Lebesgue L². -/
abbrev Operator (d : ℕ) := P102.U2.CZWeak.Operator d

/-- Local integrability off zero, the off-support formula, and the uniform
integral difference bound with constant `A`. -/
abbrev KernelHypotheses {d : ℕ} (T : Operator d) (K : Euclidean d → ℂ) (A : ℝ≥0) :=
  P102.U2.CZWeak.KernelHypotheses T K A

/-- The integral difference bound as a standalone kernel condition. -/
abbrev DifferenceBound {d : ℕ} (K : Euclidean d → ℂ) (A : ℝ≥0) :=
  P102.U2.CZLpData.DifferenceBound K A

/-- The linear weak-endpoint action takes values in measurable a.e. classes. -/
abbrev Extension (d : ℕ) := P102.U2.CZWeak.Extension d

/-- A finite exponent strictly greater than one. -/
abbrev Exponent := P102.U2.CZLpData.Exponent

/-- A bounded complex-linear operator on native Lebesgue Lᵖ. -/
abbrev StrongOperator (d : ℕ) (p : Exponent) := P102.U2.CZLpData.StrongOperator d p

/-- The weak (1,1) superlevel estimate. -/
abbrev WeakBound {d : ℕ} (S : Extension d) (C : ℝ) := P102.U2.CZWeak.WeakBound S C

/-- The endpoint and original operators agree on L¹ ∩ L². -/
abbrev Compatible {d : ℕ} (T : Operator d) (S : Extension d) := P102.U2.CZWeak.Compatible T S

/-- The strong extension and original operator agree on Lᵖ ∩ L². -/
abbrev Agrees {d : ℕ} (T : Operator d) (p : Exponent) (R : StrongOperator d p) :=
  P102.U2.CZLpData.Agrees T p R

/-- The strong extensions agree on each Lᵖ ∩ Lᑫ. -/
abbrev PairwiseCompatible {d : ℕ} (R : ∀ p : Exponent, StrongOperator d p) :=
  P102.U2.CZLpData.PairwiseCompatible R

/-- The endpoint and each strong extension agree on L¹ ∩ Lᵖ. -/
abbrev EndpointCompatible {d : ℕ} (S : Extension d) (R : ∀ p : Exponent, StrongOperator d p) :=
  P102.U2.CZLpData.EndpointCompatible S R

theorem kernelHypotheses_iff {d : ℕ} (T : Operator d) (K : Euclidean d → ℂ) (A : ℝ≥0) :
    KernelHypotheses T K A ↔
      LocallyIntegrableOn K ({0}ᶜ : Set (Euclidean d)) volume ∧
      (∀ (f : Euclidean d → ℂ) (h2 : MemLp f 2 volume) (S : Set (Euclidean d)),
        IsCompact S → (∀ᵐ y ∂volume, y ∉ S → f y = 0) →
        ∀ᵐ x ∂volume, x ∉ S → T (h2.toLp f) x = ∫ y, K (x - y) * f y) ∧
      DifferenceBound K A := by
  constructor
  · intro h
    exact ⟨h.locallyIntegrable, h.offSupport, h.difference⟩
  · rintro ⟨hLocal, hOffSupport, hDifference⟩
    exact ⟨hLocal, hOffSupport, hDifference⟩

theorem compatible_iff_ae {d : ℕ} (T : Operator d) (S : Extension d) :
    Compatible T S ↔
      ∀ (f : Euclidean d → ℂ) (h1 : MemLp f 1 volume) (h2 : MemLp f 2 volume),
        (S (h1.toLp f) : Euclidean d → ℂ) =ᵐ[volume] (T (h2.toLp f) : Euclidean d → ℂ) := by
  constructor
  · intro h f h1 h2
    have he : S (h1.toLp f) = (T (h2.toLp f) : Euclidean d →ₘ[volume] ℂ) := h f h1 h2
    rw [he]
  · intro h f h1 h2
    exact AEEqFun.ext (h f h1 h2)

end

end AN06.SingularIntegrals
