import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ClosedGameCover

namespace PC2D1.FND06.TransferI.Expected
open GameRules Cover ClosedGameCover
open PC2D1.FND05.SequenceTrees renaming Tree → PT
universe u

/-- The first player's transfer only needs the legal histories and the forgetful
projection, independently of the payoff of either game. -/
def transfer : Prop := ∀ {M : Type u} (G : Game M) (F : Set (ℕ → M))
    (k : ℕ) (S : Game (Move M)) (π : Projection k S G),
    S.tree.val = {s | Legal G F k s} →
    (∀ s, (π.project s).val = s.val.map Prod.fst) →
    Nonempty (Transfer π .I)

/-- Reconstruction from the original offer for any complete even exit.
The split into v and w is arbitrary, so v may include a safe simulation
and the first deviation. No compatibility of that simulation is required. -/
def reconstruct : Prop := ∀ {M : Type u} (G : Game M) (F : Set (ℕ → M))
    (k : ℕ) (S : Game (Move M)), S.tree.val = {s | Legal G F k s} →
    ∀ (A : Strategies S .I) (s : List M) (a b : M) (P : PT M) (v w : List M),
    s.length = 2*k → Offer G (s ++ [a]) P →
    s.map plain ++ [(a,.offer P)] ∈ A.val.val →
    Reply F P (s ++ [a,b]) (.exit (v ++ w)) →
    s.map plain ++ [(a,.offer P),(b,.exit (v ++ w))] ++ (v ++ w).map plain ∈ A.val.val

end PC2D1.FND06.TransferI.Expected
