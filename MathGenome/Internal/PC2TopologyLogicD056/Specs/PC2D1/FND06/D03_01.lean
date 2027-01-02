import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.FastCodes
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Analytic
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D02_02

namespace PC2D1.FND06.D03_01.Expected
open FND05 Presented Analytic
universe u v

def names : Prop :=
  FastCodes.Expected.arithmetic.{u} ∧ FastCodes.Expected.topology.{u} ∧
  FastCodes.Expected.computation.{u} ∧ FastCodes.Expected.classes.{u} ∧
  D02_02.ordinarySpec.{u} ∧ D02_02.relativeSpec.{u}

def presentation : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] [Nonempty X],
    ∃ (D : Data X) (Z : Set ℕ), Recursive (some Z) D

def effective : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (D : Data X)
    (z : Lightface.Base) (A : Set X),
    (Sigma11 z D A → analytic A) ∧ (Pi11 z D A → coanalytic A) ∧
    (Delta11 z D A → @MeasurableSet X (borel X) A)

def simultaneous : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (D : Data X)
    {ι : Type v} [Countable ι] (A : ι → Set X),
    ∃ Z : Set ℕ, Recursive (some Z) D ∧ ∀ i,
      (analytic (A i) ↔ Sigma11 (some Z) D (A i)) ∧
      (coanalytic (A i) ↔ Pi11 (some Z) D (A i)) ∧
      (@MeasurableSet X (borel X) (A i) ↔ Delta11 (some Z) D (A i))

end PC2D1.FND06.D03_01.Expected
