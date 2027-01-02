import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ClosedStability
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_10a
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_07

namespace PC2D1.FND06.Extinction
open TopologicalSpace Ordinal OrdinalApprox Analytic
universe u
variable {X : Type u} [TopologicalSpace X]

def dies (D : Closeds X →o Closeds X) : Set (Closeds X) :=
  {F | ∃ a : Ordinal.{u}, gfpApprox D F a = ⊥}

def piece (U : Set X) (K : Closeds X) : Closeds X :=
  ⟨closure (U ∩ (K : Set X)), isClosed_closure⟩

def remove (B : Set (Set X)) (hB : IsTopologicalBasis B)
    (H : Set (Closeds X)) (K : Closeds X) : Closeds X :=
  ⟨(K : Set X) \ ⋃ U : B, ⋃ (_ : piece U K ∈ H), U.val,
    K.isClosed.sdiff (isOpen_iUnion fun U => isOpen_iUnion fun _ => hB.isOpen U.property)⟩

def conclusions {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y]
    (e : Y → Closeds X) (D : Closeds X →o Closeds X) : Prop :=
  standardCoanalytic (e ⁻¹' dies D) ∧
  ∀ A : Set Y, standardAnalytic A → A ⊆ e ⁻¹' dies D →
    ∃ b < ω₁, ∀ F ∈ A, gfpApprox D (e F) b = ⊥

namespace Expected
def closed_extinction : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [StandardBorelSpace (Closeds X)]
    (D : Closeds X →o Closeds X), (∀ K, D K ≤ K) →
    standardAnalytic {p : Closeds X × Closeds X | p.1 ≤ D p.2} → conclusions id D

/-- On compact inputs every stage is closed inside the input, so agreement
on compacta determines all stages, including intersections at limits. -/
def compact_extinction : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace (Compacts X)] [BorelSpace (Compacts X)] [StandardBorelSpace (Compacts X)]
    (d : Compacts X →o Compacts X), (∀ K, d K ≤ K) →
    standardAnalytic {p : Compacts X × Compacts X | p.1 ≤ d p.2} →
    ∃ D : Closeds X →o Closeds X, (∀ K, D K ≤ K) ∧
      (∀ K : Compacts X, D K.toCloseds = (d K).toCloseds) ∧ conclusions Compacts.toCloseds D

def measurable_piece : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {U : Set X}, IsOpen U → Measurable (piece U)

def hereditary : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [StandardBorelSpace (Closeds X)]
    {B : Set (Set X)} (hB : IsTopologicalBasis B), B.Countable →
    ∀ H : Set (Closeds X), standardCoanalytic H → ⊥ ∈ H →
    (∀ J K : Closeds X, J ≤ K → K ∈ H → J ∈ H) →
    (∀ K, remove B hB H K ≤ K) ∧ Monotone (remove B hB H) ∧
    (∀ J K, J ≤ remove B hB H K ↔ J ≤ K ∧
      ∀ U : B, J ∈ Effros.hit U → piece U K ∉ H) ∧
    standardAnalytic {p : Closeds X × Closeds X | p.1 ≤ remove B hB H p.2}

def isolated : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [StandardBorelSpace (Closeds X)]
    {B : Set (Set X)} (hB : IsTopologicalBasis B),
    let H := {K : Closeds X | (K : Set X).Subsingleton}
    standardCoanalytic H ∧ ⊥ ∈ H ∧
    (∀ J K : Closeds X, J ≤ K → K ∈ H → J ∈ H) ∧
    ∀ (K : Closeds X) (x : X), x ∈ remove B hB H K ↔
      x ∈ K ∧ ∀ U : Set X, IsOpen U → x ∈ U → ∃ y ∈ K, y ∈ U ∧ y ≠ x
end Expected
end PC2D1.FND06.Extinction
