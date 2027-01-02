import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.FastCodes

namespace PC2D1.FND06.C05_05a
open FND05 SequenceTrees FND04.PairData
noncomputable section
universe u
variable {Y : Type u} [TopologicalSpace Y]

def net (D : Presented.Data Y) (n l : ℕ) : Set Y :=
  letI := D.metric
  ⋃ i ∈ StringCodes.decode l, Metric.closedBall (D.centers i) (MetricNames.error n)

def K (D : Presented.Data Y) (c : Baire) : Set Y :=
  (⋂ n, net D n (fstT (c n))) \
    (⋃ i ∈ {j | sndT (c j) = 1}, @MetricNames.basic Y D.metric D.centers i)

def Hyper (z : Lightface.Base) (c : Baire) :=
  Lightface.Delta11 (m := 2) (r := 0) z (fun a _ => c (a 0) = a 1)

namespace Expected
def compact : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] (D : Presented.Data Y) (c : Baire), IsCompact (K D c)

def membership : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] (z : Lightface.Base) (D : Presented.Data Y),
    FastCodes.Available z D →
    ∃ P : Lightface.Relation 0 2, Lightface.Arithmetic z P ∧
      ∀ c y, y ∈ K D c ↔ P Fin.elim0 ![c, Presented.canonical D y]

def hull : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] (z : Lightface.Base) (D : Presented.Data Y),
    FastCodes.Available z D → ∀ Q B : Set Y,
    Presented.Sigma11 z D Q → Presented.Delta11 z D B →
    IsCompact (closure Q) → closure Q ⊆ B →
    ∃ c, Hyper z c ∧ Q ⊆ K D c ∧ K D c ⊆ B
end Expected
end
end PC2D1.FND06.C05_05a
