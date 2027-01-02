import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.EnumConversions
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_02

namespace PC2D1.FND05.C03_11
open Oracle FND04.PairData Encodable
noncomputable section

def Q (e : ℕ) (σ : List Bool) : Prop :=
  ∃ τ : List Bool, List.IsPrefix σ τ ∧ (phiPrefix e τ e).Dom

def word (n : ℕ) : List Bool := (Encodable.decode (α := List Bool) n).getD []

def questions : Set ℕ := {z | Q (fstT z) (word (sndT z))}

namespace Expected
def coding : Prop := ∀ e (s : List Bool), pairT e (encode s) ∈ questions ↔ Q e s
def extensionCE : Prop := Enumeration.CE questions
def extensionK : Prop := turingLE questions K
def emptyUndecidable : Prop := ¬ ComputablePred (fun e : ℕ => Q e [])
def jointUndecidable : Prop := ¬ Enumeration.DecidableSet questions
def inversion : Prop := ∀ B : Set ℕ, turingLE K B →
  ∃ A : Set ℕ, turingEquiv (jump A) (Oracle.join A K) ∧ turingEquiv (Oracle.join A K) B
end Expected
end
end PC2D1.FND05.C03_11
