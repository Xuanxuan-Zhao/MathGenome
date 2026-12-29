import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.SignedIntegral

open Set MeasureTheory

namespace Specs.FourVolumes.AN01

def compactMeasure_extensionType : Prop :=
  ∀ (a b : ℝ) (μ : SignedMeasure (Icc a b)),
    SupportedOnIccValue (μ.map Subtype.val) a b ∧
    (∀ s : Set ℝ, MeasurableSet s → μ.map Subtype.val s = μ (Subtype.val ⁻¹' s)) ∧
    (∀ t : Set (Icc a b), MeasurableSet t → μ.map Subtype.val (Subtype.val '' t) = μ t) ∧
    (SignedMeasure.totalVariation (μ.map Subtype.val)) = μ.totalVariation.map Subtype.val

def compactMeasure_bijectionType : Prop :=
  ∀ (a b : ℝ), a < b → ∀ ν : SignedMeasure ℝ, SupportedOnIccValue ν a b →
    ∃! μ : SignedMeasure (Icc a b), μ.map Subtype.val = ν

def compactMeasure_integralType : Prop :=
  ∀ (a b : ℝ) (μ : SignedMeasure (Icc a b)) (f : ℝ → ℝ),
    (Integrable f (SignedMeasure.totalVariation (μ.map Subtype.val)) ↔
      Integrable (fun x : Icc a b => f x) μ.totalVariation) ∧
    (∫ᵛ x, f x ∂•(μ.map Subtype.val)) = ∫ᵛ x, f x ∂•μ

def compactMeasure_representativeType : Prop :=
  ∀ (a b : ℝ), a < b → ∀ (μ : SignedMeasure (Icc a b)) (g : Icc a b → ℝ),
    Integrable g μ.totalVariation →
    ∃ f : ℝ → ℝ, (∀ x : Icc a b, f x = g x) ∧
      Integrable f (SignedMeasure.totalVariation (μ.map Subtype.val)) ∧
      (∫ᵛ x, f x ∂•(μ.map Subtype.val)) = ∫ᵛ x, g x ∂•μ

def compactMeasure_uniqueType : Prop :=
  ∀ (a b : ℝ), a < b → ∀ μ ν : SignedMeasure ℝ,
    SupportedOnIccValue μ a b → SupportedOnIccValue ν a b → μ {a} = ν {a} →
    (∀ u v : ℝ, a ≤ u → u < v → v ≤ b → μ (Ioc u v) = ν (Ioc u v)) → μ = ν

end Specs.FourVolumes.AN01
