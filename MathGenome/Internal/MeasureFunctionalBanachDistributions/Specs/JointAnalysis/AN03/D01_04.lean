import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C02_04

open MeasureTheory
universe u v
noncomputable section
namespace Specs.JointAnalysis.AN03.D01_04


def RepresentsType := ∀ {X : Type u} [MeasurableSpace X] {E : Type v}
  [NormedAddCommGroup E] (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 E],
  Measure X → (X → E) → Set X → E → Prop

/-- The testing identity alone also applies to representatives before completion. -/
def RepresentsValue : RepresentsType.{u,v} := fun 𝕜 _ _ μ f A y =>
  ∀ ℓ : _ →L[𝕜] 𝕜, ℓ y = ∫ x in A, ℓ (f x) ∂μ

def integrabilityType := ∀ {X : Type u} [MeasurableSpace X] {E : Type v}
  [NormedAddCommGroup E] (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 E]
  [CompleteSpace E] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  (μ : Measure X) [μ.IsComplete], (X → E) → Prop

def ScalarlyIntegrableValue : integrabilityType.{u,v} := fun 𝕜 _ _ _ _ _ μ _ f =>
  ∀ ℓ : _ →L[𝕜] 𝕜, C02_04.scalarIntegrable_value μ (fun x => ℓ (f x))

def PettisIntegrableValue : integrabilityType.{u,v} := fun 𝕜 _ _ _ _ _ μ _ f =>
  ScalarlyIntegrableValue 𝕜 μ f ∧
    ∀ A, MeasurableSet A → ∃ y, RepresentsValue 𝕜 μ f A y

def pettisIntegralType := ∀ {X : Type u} [MeasurableSpace X] {E : Type v}
  [NormedAddCommGroup E] (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 E]
  [CompleteSpace E] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  (μ : Measure X) [μ.IsComplete] (f : X → E), PettisIntegrableValue 𝕜 μ f →
  ∀ A : Set X, MeasurableSet A → E

def pettisIntegralValue : pettisIntegralType.{u,v} := fun _ _ _ _ _ _ _ _ _ hf A hA =>
  Classical.choose (hf.2 A hA)

def represents_unique : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {E : Type v} [NormedAddCommGroup E]
    (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 E] (μ : Measure X) (f : X → E)
    (A : Set X) {y z : E}, RepresentsValue 𝕜 μ f A y → RepresentsValue 𝕜 μ f A z → y = z

def pettisIntegral_spec : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {E : Type v} [NormedAddCommGroup E]
    (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 E] [CompleteSpace E]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure X) [μ.IsComplete]
    (f : X → E) (hf : PettisIntegrableValue 𝕜 μ f) (A : Set X) (hA : MeasurableSet A),
    RepresentsValue 𝕜 μ f A (pettisIntegralValue 𝕜 μ f hf A hA)

end Specs.JointAnalysis.AN03.D01_04
