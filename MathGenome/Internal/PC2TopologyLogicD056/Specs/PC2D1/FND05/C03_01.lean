import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OracleRuns
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OraclePrograms

namespace PC2D1.FND05.C03_01.Expected
open Oracle OraclePrograms

def simulation : Prop :=
  RunSpec.correspondence ∧ RunSpec.uniform ∧ RunSpec.primitive ∧ RunSpec.exactness

def programs : Prop :=
  Spec.universal ∧ Spec.specialization ∧ Spec.padding ∧ Spec.strictComposition ∧
  Spec.substitution ∧ Spec.ordinary

def useBound : Prop := ∀ (l : Log) (u : ℕ),
  use l ≤ u ↔ ∀ q ∈ l, q.1 < u

def stability : Prop := ∀ e a b x y u,
  y ∈ eval e a x → u ∈ runUse e a x → (∀ i, i < u → a i = b i) →
  y ∈ eval e b x ∧ u ∈ runUse e b x

def finiteOracleComputations : Prop :=
  simulation ∧ programs ∧ useBound ∧ RunSpec.persistence ∧ stability ∧ RunSpec.chain

/-- A timeout is coded by zero and a successful result by its successor. -/
def boundedSimulator : Prop :=
  ∃ b, ∀ X e x s, phi b X (FND04.PairData.pairT e (FND04.PairData.pairT x s)) =
    Part.some (Option.casesOn (phiStage e X x s) 0 Nat.succ)

def fullFiniteOracleComputations : Prop :=
  boundedSimulator ∧ finiteOracleComputations

end PC2D1.FND05.C03_01.Expected
