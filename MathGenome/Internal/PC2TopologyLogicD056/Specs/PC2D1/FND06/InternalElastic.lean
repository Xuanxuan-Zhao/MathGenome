import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalRecordTests

open JointFoundations.FND02
namespace PC2D1.FND06.InternalElastic
open PreExtender TypeRecords
universe u

/-- The arity and vector both belong to the model. This applies in particular
to any hierarchy supplied by D01_09e1.available. -/
def Expected.unbounded : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M), SetTheory.models W.r Core.ZFC →
    ∀ H : {A // Hierarchy W A}, ∀ δ η, Woodin.IsWoodin W.r δ →
    IsOrdinal W.r η → W.r δ η → ∀ n x, Internal.Tuple W η n x →
    ∀ β, W.r β δ → ∃ κ, W.r β κ ∧ W.r κ δ ∧ Inacc W κ ∧
      ∃ s b, Internal.Succ W η s ∧ Internal.Realizes W H.val s δ n x κ b ∧
        Internal.Elastic W n b

end PC2D1.FND06.InternalElastic
