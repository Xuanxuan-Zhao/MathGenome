import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Oracle
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Enumeration

namespace PC2D1.FND05.RelativeEnumeration
open Oracle FND04.PairData

def domain (e : ℕ) (X : Set ℕ) : Set ℕ := {x | (phi e X x).Dom}
def projection (R : Set ℕ) : Set ℕ := {x | ∃ j, pairT x j ∈ R}

namespace Spec

def conversions : Prop :=
  (∃ k : ℕ → ℕ, Computable k ∧ ∀ e X A, enumerates e X A → domain (k e) X = A) ∧
  (∃ k : ℕ → ℕ, Computable k ∧ ∀ e X, ∃ R,
    computes (k e) X (characteristic R) ∧ projection R = domain e X) ∧
  (∃ k : ℕ → ℕ, Computable k ∧ ∀ e X R,
    computes e X (characteristic R) → enumerates (k e) X (projection R))

def presentations : Prop := ∀ A X,
  (enumerable A X ↔ ∃ e, domain e X = A) ∧
  (enumerable A X ↔ ∃ R, turingLE R X ∧ projection R = A)

def decisions : Prop :=
  (∃ k l : ℕ → ℕ, Computable k ∧ Computable l ∧ ∀ e X A,
    computes e X (characteristic A) → enumerates (k e) X A ∧ enumerates (l e) X Aᶜ) ∧
  (∃ k : ℕ → ℕ → ℕ, Computable₂ k ∧ ∀ e d X A,
    enumerates e X A → enumerates d X Aᶜ → computes (k e d) X (characteristic A)) ∧
  ∀ A X, turingLE A X ↔ enumerable A X ∧ enumerable Aᶜ X

def diagonal : Prop :=
  (∃ k : ℕ → ℕ → ℕ, Computable₂ k ∧ ∀ e x X z, phi (k e x) X z = Register.phi e x) ∧
  (∃ k : ℕ → ℕ → ℕ, Computable₂ k ∧ ∀ e x z, Register.phi (k e x) z = phi e ∅ x) ∧
  Enumeration.ManyOne Enumeration.K Oracle.K ∧ Enumeration.ManyOne Oracle.K Enumeration.K

end Spec
end PC2D1.FND05.RelativeEnumeration
