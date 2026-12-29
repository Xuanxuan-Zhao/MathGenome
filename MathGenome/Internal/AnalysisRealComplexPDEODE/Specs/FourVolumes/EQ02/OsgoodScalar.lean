import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Modulus

open Set MeasureTheory FourVolumes.EQ02
namespace Specs.FourVolumes.EQ02.OsgoodScalar

def forwardType : Prop :=
  ∀ {a b : ℝ} {d k ω : ℝ → ℝ}, a ≤ b → OsgoodModulus ω →
    IntegrableOn k (Icc a b) → (∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t) →
    AbsolutelyContinuousOnInterval d a b → (∀ t ∈ Icc a b, 0 ≤ d t) →
    d a = 0 → (∀ᵐ t ∂volume.restrict (Icc a b), deriv d t ≤ k t * ω (d t)) →
    ∀ t ∈ Icc a b, d t = 0

def backwardType : Prop :=
  ∀ {a b : ℝ} {d k ω : ℝ → ℝ}, a ≤ b → OsgoodModulus ω →
    IntegrableOn k (Icc a b) → (∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t) →
    AbsolutelyContinuousOnInterval d a b → (∀ t ∈ Icc a b, 0 ≤ d t) →
    d b = 0 → (∀ᵐ t ∂volume.restrict (Icc a b), -deriv d t ≤ k t * ω (d t)) →
    ∀ t ∈ Icc a b, d t = 0

end Specs.FourVolumes.EQ02.OsgoodScalar
