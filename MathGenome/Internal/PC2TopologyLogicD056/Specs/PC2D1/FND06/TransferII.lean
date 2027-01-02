import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ClosedGameCover

namespace PC2D1.FND06.TransferII
open GameRules Cover ClosedGameCover
universe u

/-- The transfer uses only the legal histories and the forgetful projection. -/
def Expected.transfer : Prop :=
  ∀ {M : Type u} (G : Game M) (F : Set (ℕ → M)) (k : ℕ)
    (S : Game (Move M)) (π : Projection k S G),
    S.tree.val = {s | Legal G F k s} →
    (∀ s, (π.project s).val = s.val.map Prod.fst) →
    Nonempty (Transfer π .II)

end PC2D1.FND06.TransferII
