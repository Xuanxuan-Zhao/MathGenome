import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Types
import Mathlib.SetTheory.Cardinal.Regular

open FirstOrder FirstOrder.Language Cardinal
universe u v w z
namespace Specs.JointFoundations.FND03

def sizedSat_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Infinite M]
    (κ μ : Cardinal.{z}), κ.IsRegular → κ ≤ μ →
    lift.{z} #M ≤ lift.{w} μ → μ ^< κ = μ →
    lift.{z} (2 ^ max L.card ℵ₀) ≤ lift.{max u v} μ →
    ∃ (N : Type z) (_ : L.Structure N) (_ : Nonempty N),
      Nonempty (M ↪ₑ[L] N) ∧ #N = μ ∧ IsSaturated_value L N κ

end Specs.JointFoundations.FND03
