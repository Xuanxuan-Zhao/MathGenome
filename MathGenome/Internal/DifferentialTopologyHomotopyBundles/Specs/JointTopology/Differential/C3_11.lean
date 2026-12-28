import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Morse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DFiltrationRanks

noncomputable section
namespace JointTopology.MorseInequalities
open SmoothManifolds MorseData FiltrationRanks Finset
universe u v

def criticalCount {n : ℕ} {a : ModelKind} {M : Type v} [TopologicalSpace M]
    (S : Manifold n a M) (f : M → ℝ) (j : ℕ) :=
  Nat.card {p // HasIndex S f p j}

def signedSum (m : ℕ → ℕ) (r : ℕ) : ℤ :=
  ∑ j ∈ range (r+1), (-1 : ℤ)^(r-j) * m j

def eulerSum (m : ℕ → ℕ) (n : ℕ) : ℤ :=
  ∑ j ∈ range (n+1), (-1 : ℤ)^j * m j

/-- TOP02-3.11. The polynomial identity M = B + (1+X)Q is
given coefficientwise in every degree. -/
def inequalitiesType : Prop :=
  ∀ (K : Type u) [Field K] {n : ℕ} {a : ModelKind} {M : Type v}
    [TopologicalSpace M] [CompactSpace M] (S : Manifold n a M)
    (f : M → ℝ), boundary S = ∅ → IsMorse S f →
    let m := criticalCount S f
    let B := b K (TopCat.of M)
    (∀ j, {p | HasIndex S f p j}.Finite ∧ FiniteDimensional K (H K (TopCat.of M) j) ∧
      (n < j → Subsingleton (H K (TopCat.of M) j))) ∧
    (∃ Q : Polynomial ℕ, (∀ j ≥ n, Q.coeff j = 0) ∧
      ∀ j, m j = B j + Q.coeff j + (if j = 0 then 0 else Q.coeff (j-1))) ∧
    (∀ j, B j ≤ m j) ∧
    (∀ r ≤ n, signedSum B r ≤ signedSum m r) ∧
    signedSum m n = signedSum B n ∧
    eulerSum m n = eulerSum B n

end JointTopology.MorseInequalities
