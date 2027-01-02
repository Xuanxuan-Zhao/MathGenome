import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RankSearch

namespace PC2D1.FND06.D01_13
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Absolute Core.Recursion
open RankSearch RankSearch.Internal
universe u

/-- Model truth for the real-coded normal form. The code r is read through
its bits on omega. The section relation is on natural numbers coding nodes. -/
def Holds {M : Type u} (E : M → M → Prop) (o r x : M) : Prop :=
  ∃ y, Maps E y o o ∧ ∃ R, SectionRel E o r x y R ∧ minimalProperty E o R

open FND05 SequenceTrees

def Numerals {M : Type u} (E : M → M → Prop) (o : M) (ν : ℕ → M) :=
  voidSet E (ν 0) ∧ (∀ n, nextSet E (ν n) (ν (n+1))) ∧ (∀ n, E (ν n) o)

/-- Read a relative test directly on the digits of model reals, without
requiring the computed comparison table to be a set of the model. -/
def TestHolds {M : Type u} (E : M → M → Prop) (o : M) (ν : ℕ → M)
    (d : Set ℕ) (X : M) :=
  ∃ Y, Maps E Y o o ∧ ∃ x y : Baire,
    (∀ i, graphValue E X (ν i) (ν (x i))) ∧
    (∀ i, graphValue E Y (ν i) (ν (y i))) ∧
    ∃ R, (∀ a b, graphValue E R a b ↔
      ∃ i j, ν i = a ∧ ν j = b ∧ Triggered d x y i j) ∧ minimalProperty E o R

namespace Expected

def trees : Prop := AbsoluteTree.Expected.absolute.{u}

/-- For each common real code and input, with countability interpreted
only in the larger model. S may be a transitive inner class. -/
def sigma12 : Prop :=
  ∀ {N : Type u} [Nonempty N] (E : N → N → Prop), SetTheory.models E Core.ZFC →
  ∀ S : Set N, SetTheory.transitiveModel E S Core.ZFC →
  ∀ o : S, leastInductive (sub E S) o →
    (∀ a, isOrdSet E a → CountableIn E o.val a → a ∈ S) →
  ∀ r x : S, Maps (sub E S) x o o →
    (Holds (sub E S) o r x ↔ Holds E o.val r.val x.val)

/-- Closure on standard bits, even for a possibly nonstandard model. -/
def computeTable : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), SetTheory.models E Core.ZFC →
  ∀ o, leastInductive E o → ∀ ν, Numerals E o ν →
  ∀ r d, Oracle.turingLE d {n | E (ν n) r} →
    ∃ t, incl E t o ∧ ∀ n, E (ν n) t ↔ n ∈ d

/-- For transitive universes the ambient membership is well founded.
All computations relative to the given parameter are covered. -/
def relativeTests : Prop :=
  ∀ {N : Type u} [Nonempty N] (E : N → N → Prop), SetTheory.models E Core.ZFC →
  WellFounded E → ∀ S : Set N, SetTheory.transitiveModel E S Core.ZFC →
  ∀ o : S, leastInductive (sub E S) o →
    (∀ a, isOrdSet E a → CountableIn E o.val a → a ∈ S) →
  ∃ ν, Numerals (sub E S) o ν ∧ Numerals E o.val (Subtype.val ∘ ν) ∧
    ∀ r : S, ∀ d, Oracle.turingLE d {n | E (ν n).val r.val} →
    ∃ t : S, incl (sub E S) t o ∧ (∀ n, E (ν n).val t.val ↔ n ∈ d) ∧
    ∀ X : S, Maps (sub E S) X o o →
      (TestHolds (sub E S) o ν d X ↔ Holds (sub E S) o t X) ∧
      (TestHolds E o.val (Subtype.val ∘ ν) d X.val ↔ Holds E o.val t.val X.val) ∧
      (TestHolds (sub E S) o ν d X ↔ TestHolds E o.val (Subtype.val ∘ ν) d X.val)

end Expected
end PC2D1.FND06.D01_13
