import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Extinction
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_08

namespace PC2D1.FND06.C02_09a
open TopologicalSpace Ordinal OrdinalApprox Analytic Extinction RankBound
universe u

def ranked {X Y : Type u} [TopologicalSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (e : Y → Closeds X) (D : Closeds X →o Closeds X) : Prop :=
  conclusions e D ∧ ∃ r : Y → Ordinal.{u},
    (∀ F ∈ e ⁻¹' dies D, r F < ω₁ ∧
      IsLeast {a | gfpApprox D (e F) a = ⊥} (r F)) ∧
    Comparisons (e ⁻¹' dies D) r

namespace Expected
def closed_extinction : Prop := Extinction.Expected.closed_extinction.{u}
def compact_extinction : Prop := Extinction.Expected.compact_extinction.{u}

def closed_rank : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [SigmaCompactSpace X]
    [StandardBorelSpace (Closeds X)] (D : Closeds X →o Closeds X),
    (∀ K, D K ≤ K) → Measurable D → ranked id D

def compact_rank : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace (Compacts X)] [BorelSpace (Compacts X)] [StandardBorelSpace (Compacts X)]
    (d : Compacts X →o Compacts X), (∀ K, d K ≤ K) → Measurable d →
    ∃ D : Closeds X →o Closeds X, (∀ K, D K ≤ K) ∧
      (∀ K : Compacts X, D K.toCloseds = (d K).toCloseds) ∧ ranked Compacts.toCloseds D
end Expected
end PC2D1.FND06.C02_09a
