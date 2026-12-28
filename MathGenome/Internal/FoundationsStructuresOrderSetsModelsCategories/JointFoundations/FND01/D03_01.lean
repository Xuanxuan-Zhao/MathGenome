import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.D03_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.SimpleRoot
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.AlgebraicTower

open Polynomial IntermediateField
namespace JointFoundations.FND01
universe u v w

theorem simpleAlgebraicAdjunction :
    Specs.JointFoundations.FND01.simpleAlgebraicAdjunction.{u,v,w} := by
  refine ⟨simpleRoot, ?_, simpleEvaluation, simpleEmbedding, ?_,
    finiteDimensional_adjoin_of_algebraic, isAlgebraic_of_tower, algebraic_extension_trans⟩
  · intro F _ p hm hi hd
    obtain ⟨_, _, _, B, _, hdim⟩ := simpleRoot p hm hi hd
    exact B.finrank.trans hdim
  · intro F _ K _ _ E _ a σ b τ hσ hb
    refine ⟨τ.injective, fun q => ?_⟩
    have h : (algebraMap E E).comp σ = τ.comp (algebraMap F F⟮a⟯) := by
      rw [hσ]
      rfl
    rw [map_aeval_eq_aeval_map h, hb, coe_aeval_eq_eval]

end JointFoundations.FND01
