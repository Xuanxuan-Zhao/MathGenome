import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Presentability

open CategoryTheory
namespace Specs.JointFoundations.FND08
universe w u

def locallyPresentableEnlargementType : Prop :=
  ∀ (C : Type u) [Category.{w} C] (κ μ : Cardinal.{w})
    [Fact κ.IsRegular] [Fact μ.IsRegular],
    CardinalLocallyPresentable C κ → κ ≤ μ → CardinalLocallyPresentable C μ

def eventuallyPresentableType : Prop :=
  ∀ {C : Type u} [Category.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular],
    CardinalLocallyPresentable C κ → ∀ X : C,
    ∃ θ : Cardinal.{w}, θ.IsRegular ∧ κ ≤ θ ∧
      ∀ μ : Cardinal.{w}, ∀ [Fact μ.IsRegular], θ ≤ μ → CardinalPresentable X μ

/-- A family indexed by a small type allows repetitions and the empty family. -/
def uniformlyEventuallyPresentableType : Prop :=
  ∀ {C : Type u} [Category.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular],
    CardinalLocallyPresentable C κ → ∀ {I : Type w} (X : I → C),
    ∃ θ : Cardinal.{w}, θ.IsRegular ∧ κ ≤ θ ∧
      ∀ μ : Cardinal.{w}, ∀ [Fact μ.IsRegular], θ ≤ μ → ∀ i, CardinalPresentable (X i) μ

end Specs.JointFoundations.FND08
