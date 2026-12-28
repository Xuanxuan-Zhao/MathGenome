import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Sorted

open JointFoundations.FND03.Sorted Filter
namespace Specs.JointFoundations.FND03.Sorted
universe u v w z i

def holds_ultraproduct_type : Prop :=
  ∀ {L : Signature.{u,v}} {I : Type i} (U : Ultrafilter I) (M : I → Model.{u,v,w} L)
    {V : Type z} {τ : V → L.S} (φ : Formula L τ) (ρ : ∀ i, Assignment (M i) τ),
    Holds (reducedProduct U.toFilter M) φ
      (fun x => classOf U.toFilter (D := fun i => (M i).D (τ x)) (fun i => ρ i x)) ↔
    ∀ᶠ i in U.toFilter, Holds (M i) φ (ρ i)

def holds_diagonal_type : Prop :=
  ∀ {L : Signature.{u,v}} {I : Type i} (U : Ultrafilter I) (M : Model.{u,v,w} L)
    {V : Type z} {τ : V → L.S} (φ : Formula L τ) (ρ : Assignment M τ),
    Holds (ultrapower U M) φ (fun x => diagonal U (ρ x)) ↔ Holds M φ ρ

def diagonal_injective_type : Prop :=
  ∀ {I : Type i} (U : Ultrafilter I) {S : Type w}, Function.Injective (diagonal U (S := S))

end Specs.JointFoundations.FND03.Sorted
