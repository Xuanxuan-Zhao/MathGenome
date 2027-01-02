import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.FastCodes
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_03

namespace PC2D1.FND06.D03_02
open FND05 Lightface SequenceTrees Oracle StringCodes KBOrder C05_01 C05_02
noncomputable section
universe u

/-- A real marks strings by 1. A branch must have every prefix marked,
so arbitrary inputs describe trees by retaining only prefix-closed runs. -/
def wfCodes : Set Baire :=
  {x | ¬ ∃ w : Baire, ∀ n, x (code (SequenceTrees.initial w n)) = 1}

def treeName (T : SequenceTrees.Tree ℕ) := characteristic (code '' T.val)

def Representation {m r} (z : Base) (P : Lightface.Relation m r) : Prop :=
  (∃ T : Trees m r, RecursiveFamily z T ∧ P = projects T) ∧
  ∃ S : Numbers m → Reals r → SequenceTrees.Tree ℕ,
    (∀ a x, P a x ↔ ∃ w, w ∈ body (S a x)) ∧
    ∃ d, ∀ a x q, treeName (S a x) q ∈ phi d (inputOracle z x)
      (FND04.PairData.pairT (num a) q)

namespace Expected
def projection : Prop :=
  (∀ {m r} (z : Base) (P : Lightface.Relation m r), Sigma11 z P → Representation z P) ∧
  C05_01.Expected.universality

def names : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (z : Base) (D : Presented.Data X),
    FastCodes.Available z D → ∀ A, Presented.Sigma11 z D A →
      ∀ k, Representation z (FastCodes.imageRel D k A)

def completeness : Prop := ∀ z : Base,
  Pi11 z (reals wfCodes) ∧
  (∀ T, treeName T ∈ wfCodes ↔ WellFoundedTree T) ∧
  ∀ A, Pi11 z (reals A) → ∃ S : Baire → SequenceTrees.Tree ℕ,
    (∃ d, ∀ x : Reals 1, computes d (inputOracle z x) (treeName (S (x 0)))) ∧
    ∀ x, x ∈ A ↔ treeName (S x) ∈ wfCodes

def indices : Prop := ∀ z : Base, ∃ T : ℕ → SequenceTrees.Tree ℕ,
  (∃ d, ∀ i q, characteristic {_n : ℕ | decode q ∈ (T i).val} 0 ∈
    phi d (oracle z) (FND04.PairData.pairT i q)) ∧
  Pi11 z (integers {i | WellFoundedTree (T i)}) ∧
  ¬ Sigma11 z (integers {i | WellFoundedTree (T i)})

def bound : Prop :=
  ∀ (z : Base) (A : Set Baire), Sigma11 z (reals A) → A ⊆ wellOrders →
    ∃ γ ∈ recursiveTypes z, γ < omegaOne z ∧ ∀ x ∈ A, ∀ h : ofName {i | x i = 1} ∈ WO,
      orderType (ofName {i | x i = 1}) h < γ
end Expected
end
end PC2D1.FND06.D03_02
