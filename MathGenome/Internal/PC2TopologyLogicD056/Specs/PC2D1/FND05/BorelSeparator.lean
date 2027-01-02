import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BorelSyntax
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_01

namespace PC2D1.FND05.BorelSeparator
open SequenceTrees Lightface BorelSyntax C05_01 Oracle
noncomputable section

def proj (T : Trees 0 1) : Set Baire :=
  {x | projects T Fin.elim0 (fun _ => x)}

def Expected.separate : Prop :=
  ∃ k l : ℕ → ℕ → ℕ, Primrec₂ k ∧ Primrec₂ l ∧
    ∀ (z : Base) (T S : Trees 0 1) (e d : ℕ),
      computes e (oracle z) (characteristic (nodeSet T)) →
      computes d (oracle z) (characteristic (nodeSet S)) →
      ∃ D : SyntaxTree,
        computes (k e d) (oracle z) (characteristic (StringCodes.code '' D.tree.val)) ∧
        computes (l e d) (oracle z) (fun q => encode false (D.label (StringCodes.decode q))) ∧
        (Disjoint (proj T) (proj S) → ∃ h : Valid z D,
          proj T ⊆ denotes ⟨D,h⟩ ∧ Disjoint (denotes ⟨D,h⟩) (proj S))
end
end PC2D1.FND05.BorelSeparator
