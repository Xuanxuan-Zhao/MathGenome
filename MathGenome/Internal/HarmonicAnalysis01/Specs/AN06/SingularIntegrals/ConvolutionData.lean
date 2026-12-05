import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Euclidean
import MathGenome.Internal.FourierSobolev.Specs.P102.U2.CZLp

/-!
# Calderón–Zygmund convolution data

The data for AN-06, Theorem 2.1, with the Chapter 1 Euclidean space and
Lebesgue measure. Each compatibility predicate ranges over the entire
intersection of the two input spaces.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Specs.AN06.SingularIntegrals

open Specs.AN06.Fourier (Euclidean L2)

noncomputable section

def operatorType : Type 1 := ℕ → Type
abbrev Operator : operatorType := fun d => L2 d →L[ℂ] L2 d

def kernelHypothesesType : Type :=
  ∀ {d : ℕ}, Operator d → (Euclidean d → ℂ) → ℝ≥0 → Prop
abbrev KernelHypotheses : kernelHypothesesType := @P102.U2.CZWeak.KernelHypotheses

def differenceBoundType : Type := ∀ {d : ℕ}, (Euclidean d → ℂ) → ℝ≥0 → Prop
def DifferenceBound : differenceBoundType := fun K A =>
  ∀ h, h ≠ 0 →
    (∫⁻ z in {z | 2 * ‖h‖ < ‖z‖}, ‖K (z - h) - K z‖ₑ) ≤ (A : ℝ≥0∞)

def extensionType : Type 1 := ℕ → Type
abbrev Extension : extensionType := fun d =>
  Lp ℂ 1 (volume : Measure (Euclidean d)) →ₗ[ℂ] (Euclidean d →ₘ[volume] ℂ)

def exponentType : Type 1 := Type
abbrev Exponent : exponentType := P102.U2.CZLpData.Exponent

def strongOperatorType : Type 1 := ℕ → Exponent → Type
abbrev StrongOperator : strongOperatorType := fun d p =>
  Lp ℂ p.val (volume : Measure (Euclidean d)) →L[ℂ]
    Lp ℂ p.val (volume : Measure (Euclidean d))

def weakBoundType : Type := ∀ {d : ℕ}, Extension d → ℝ → Prop
def WeakBound : weakBoundType := fun {d} S C =>
  ∀ (f : Lp ℂ 1 (volume : Measure (Euclidean d))) (t : ℝ), 0 < t →
    volume {x | t < ‖S f x‖} ≤ ENNReal.ofReal (C / t) * ENNReal.ofReal ‖f‖

def compatibleType : Type := ∀ {d : ℕ}, Operator d → Extension d → Prop
def Compatible : compatibleType := fun {d} T S =>
  ∀ (f : Euclidean d → ℂ) (h1 : MemLp f 1 volume) (h2 : MemLp f 2 volume),
    S (h1.toLp f) = (T (h2.toLp f) : Euclidean d →ₘ[volume] ℂ)

def agreesType : Type := ∀ {d : ℕ}, Operator d → (p : Exponent) → StrongOperator d p → Prop
def Agrees : agreesType := fun {d} T p R =>
  ∀ (f : Euclidean d → ℂ) (hp : MemLp f p.val volume) (h2 : MemLp f 2 volume),
    (R (hp.toLp f) : Euclidean d → ℂ) =ᵐ[volume] (T (h2.toLp f) : Euclidean d → ℂ)

def pairwiseCompatibleType : Type := ∀ {d : ℕ}, (∀ p : Exponent, StrongOperator d p) → Prop
def PairwiseCompatible : pairwiseCompatibleType := fun {d} R =>
  ∀ (p q : Exponent) (f : Euclidean d → ℂ)
    (hp : MemLp f p.val volume) (hq : MemLp f q.val volume),
    (R p (hp.toLp f) : Euclidean d → ℂ) =ᵐ[volume] (R q (hq.toLp f) : Euclidean d → ℂ)

def endpointCompatibleType : Type :=
  ∀ {d : ℕ}, Extension d → (∀ p : Exponent, StrongOperator d p) → Prop
def EndpointCompatible : endpointCompatibleType := fun {d} S R =>
  ∀ (p : Exponent) (f : Euclidean d → ℂ)
    (h1 : MemLp f 1 volume) (hp : MemLp f p.val volume),
    (R p (hp.toLp f) : Euclidean d → ℂ) =ᵐ[volume] (S (h1.toLp f) : Euclidean d → ℂ)

def kernelHypothesesIffType : Prop :=
  ∀ {d : ℕ} (T : Operator d) (K : Euclidean d → ℂ) (A : ℝ≥0),
    KernelHypotheses T K A ↔
      LocallyIntegrableOn K ({0}ᶜ : Set (Euclidean d)) volume ∧
      (∀ (f : Euclidean d → ℂ) (h2 : MemLp f 2 volume) (S : Set (Euclidean d)),
        IsCompact S → (∀ᵐ y ∂volume, y ∉ S → f y = 0) →
        ∀ᵐ x ∂volume, x ∉ S → T (h2.toLp f) x = ∫ y, K (x - y) * f y) ∧
      DifferenceBound K A

def compatibleIffAeType : Prop :=
  ∀ {d : ℕ} (T : Operator d) (S : Extension d),
    Compatible T S ↔
      ∀ (f : Euclidean d → ℂ) (h1 : MemLp f 1 volume) (h2 : MemLp f 2 volume),
        (S (h1.toLp f) : Euclidean d → ℂ) =ᵐ[volume] (T (h2.toLp f) : Euclidean d → ℂ)

end

end Specs.AN06.SingularIntegrals
