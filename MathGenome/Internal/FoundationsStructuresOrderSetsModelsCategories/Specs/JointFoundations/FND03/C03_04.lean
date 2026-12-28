import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.SatExt
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.SizedSat
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.BackForth

open FirstOrder FirstOrder.Language Cardinal
universe u v w z t
namespace Specs.JointFoundations.FND03

def saturationExistence_type : Prop :=
  saturatedExtension_type.{u,v,w,z} ∧ sizedSat_type.{u,v,w,z}

def saturationExtension_type : Prop :=
  IsPartialElementary_forth_type.{u,v,w,z,t} ∧
  IsPartialElementary_back_type.{u,v,w,z,t} ∧
  IsPartialElementary_extendEquiv_type.{u,v,w,z,t}

def saturatedUnique_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {N : Type z} [L.Structure N] [Nonempty N] {κ : Cardinal.{t}},
    IsSaturated_value L M κ → IsSaturated_value L N κ →
    lift.{t} #M = lift.{w} κ → lift.{t} #N = lift.{z} κ →
    M ≅[L] N → Nonempty (M ≃[L] N)

def stronglyHomogeneous_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{t}}, IsSaturated_value L M κ → lift.{t} #M = lift.{w} κ →
    ∀ {A : Set M} {f : A → M}, IsPartialElementary_value L A f →
      lift.{t} #A < lift.{w} κ → ∃ e : M ≃[L] M, ∀ a : A, e a = f a

end Specs.JointFoundations.FND03
