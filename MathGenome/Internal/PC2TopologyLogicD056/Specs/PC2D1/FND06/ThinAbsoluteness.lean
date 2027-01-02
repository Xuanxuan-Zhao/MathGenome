import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ThinGraph
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_13

namespace PC2D1.FND06.ThinAbsoluteness
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Absolute
open Bernstein ThinGraph RankSearch.Internal D01_13 FND05 SequenceTrees
universe u

/-- The first component is a binary sequence, the other four are binary relations. -/
abbrev Digit := ℕ ⊕ (Fin 4 × ℕ × ℕ)
abbrev Tables := Digit → Σ n : ℕ, (Fin n → Bool) → Bool

def read (t : Tables) (x : Cantor) (i : Digit) : Bool :=
  (t i).2 (fun j => x j.val)

/-- Interpret the same arithmetic syntax and parameter in the indicated universe.
No functionality of the reinterpreted relation is required. -/
def Interprets {M : Type u} (E : M → M → Prop) (o : M) (p : Bernstein.Test) (k G : M) :=
  (∀ b, E b G → ∃ x z, kuratowski E x z b) ∧
  ∀ x z, graphValue E G x z ↔ setIncl E x o ∧
    ∃ d f g a, Binary E o d ∧ Binary E o f ∧ Binary E o g ∧ Binary E o a ∧
      Pack E d f g a z ∧ Matrix E o p k x d f g a

namespace Expected

def tables : Prop :=
  ∀ A : Set (Digit → Bool),
    (∃ f : Cantor → Digit → Bool, Continuous f ∧ Function.Injective f ∧ ∀ x, f x ∈ A) ↔
    ∃ t : Tables, (∀ x y, (∀ i, read t x i = read t y i) → x = y) ∧ ∀ x, read t x ∈ A

def preserveSize : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), SetTheory.models E Core.ZFC →
    ∀ S : Set M, SetTheory.transitiveModel E S Core.ZFC →
    ∀ o l G : S, isSuccessorCardinal (sub E S) o l →
      isSuccessorCardinal E o.val l.val →
      ¬ injectsInto (sub E S) G o → ¬ injectsInto E G.val o.val

/-- One relative comparison table works in every well-founded universe reading
the given parameter. The unused input X can be any Baire real. -/
def normalForm : Prop :=
  ∀ (p : Bernstein.Test) (r : Set ℕ), ∃ d, Oracle.turingLE d r ∧
    ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), SetTheory.models E Core.ZFC →
      WellFounded E → ∀ o, leastInductive E o → ∀ ν, Numerals E o ν →
      ∀ k, setIncl E k o → (∀ n, E (ν n) k ↔ n ∈ r) →
      ∀ G, Interprets E o p k G → ∀ X, Maps E X o o →
        (¬ ThinProduct E o G ↔ TestHolds E o ν d X)

/-- Applies in particular to the code and graph supplied by ThinGraph in L[r]. -/
def transfer : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), SetTheory.models E Core.ZFC →
    WellFounded E → ∀ S : Set M, SetTheory.transitiveModel E S Core.ZFC →
    ∀ o l : S, leastInductive (sub E S) o →
      isSuccessorCardinal (sub E S) o l → isSuccessorCardinal E o.val l.val →
    ∀ t p r C k G, Selects (sub E S) o t p r C k G →
      ¬ injectsInto (sub E S) G o → ThinProduct (sub E S) o G →
      ¬ injectsInto E G.val o.val ∧
      ∃ H, Interprets E o.val p k.val H ∧ setIncl E G.val H ∧
        ¬ injectsInto E H o.val ∧ ThinProduct E o.val H
end Expected
end PC2D1.FND06.ThinAbsoluteness
