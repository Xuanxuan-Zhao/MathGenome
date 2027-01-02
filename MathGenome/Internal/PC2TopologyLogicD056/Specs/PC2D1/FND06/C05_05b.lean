import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ResidualCodes

namespace PC2D1.FND06.C05_05b.Expected
open FND05 SequenceTrees C05_05a
universe u

def cover : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] (z : Lightface.Base) (D : Presented.Data Y),
    FastCodes.Available z D → ∀ B : Set Y, Presented.Delta11 z D B →
    (∃ L : ℕ → Set Y, (∀ n, IsCompact (L n)) ∧ B = ⋃ n, L n) →
    ∀ y ∈ B, ∃ c, Hyper z c ∧ y ∈ K D c ∧ K D c ⊆ B

attribute [local instance] PiNat.dist in
def baire : Prop :=
  IsClosed (Set.univ : Set Baire) ∧
  (∀ F : Set Baire, F.Finite → ∃ x : Baire, ∀ y ∈ F, (1 : ℝ) / 2 < dist x y) ∧
  ∀ L : ℕ → Set Baire, (∀ n, IsCompact (L n)) → ∃ x, ∀ n, x ∉ L n

end PC2D1.FND06.C05_05b.Expected
