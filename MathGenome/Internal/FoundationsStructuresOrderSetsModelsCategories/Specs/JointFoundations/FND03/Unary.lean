import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Cells

open Set FirstOrder
universe u v w
namespace JointFoundations.FND03
variable {M : Type w} [LinearOrder M]

def UnaryGraph (D : Set M) (f : M → M) : Set (M × M) :=
  {p | p.1 ∈ D ∧ p.2 = f p.1}

def UniformComparison (f : M → M) (c : Ordering) (S : Set M) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x < y → compare (f x) (f y) = c

def PreparedUnary [TopologicalSpace M] (f : M → M) (S : Set M) : Prop :=
  ContinuousOn f S ∧ ∃ c, UniformComparison f c S

/-- Order-neighborhood formulation including the two infinite values. -/
def Approaches (f : M → M) (l : WithBotTop M) (E : (M → Prop) → Prop) : Prop :=
  (∀ r : M, WithBotTop.coe r < l → E (fun x => r < f x)) ∧
  (∀ r : M, l < WithBotTop.coe r → E (fun x => f x < r))

end JointFoundations.FND03

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

/-- P x d says that the chosen color persists from x up to d.
The initial segments encode extended endpoints without choosing representatives. -/
def recordInterval_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M],
  OMinimal L M → ∀ {A : Set M} {P : M → M → Prop},
  A.Definable₂ L {p | P p.1 p.2} → ∀ a b : M, a < b →
  (∀ x ∈ Ioo a b, ∃ d, x < d ∧ P x d) →
  (∀ x ∈ Ioo a b, ∀ d e, d < e → P x e → P x d) →
  ∃ s t : M, a ≤ s ∧ s < t ∧ t ≤ b ∧ ∀ x ∈ Ioo s t, P x t

def monotoneSubinterval_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M], OMinimal L M →
    ∀ {A D : Set M} {f : M → M}, A.Definable₂ L (UnaryGraph D f) →
    ∀ a b : M, a < b → Ioo a b ⊆ D →
    ∃ s t : M, s < t ∧ Ioo s t ⊆ Ioo a b ∧ PreparedUnary f (Ioo s t)

def globalComparison_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M],
    OMinimal L M → ∀ {A D : Set M} {f : M → M}, A.Definable₂ L (UnaryGraph D f) →
    ∀ (S : Set M), OrdConnected S → S ⊆ D → ∀ c,
    (∀ x ∈ S, ∃ a b, x ∈ Ioo a b ∧ UniformComparison f c (Ioo a b)) →
    UniformComparison f c S

def unaryPartition_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M], OMinimal L M →
    ∀ {A D : Set M} {f : M → M}, A.Definable₂ L (UnaryGraph D f) →
    ∃ P : Set (Set M), P.Finite ∧ ⋃₀ P = D ∧ P.PairwiseDisjoint id ∧
      ∀ S ∈ P, A.Definable₁ L S ∧ LinePiece S ∧ PreparedUnary f S

def unaryLimits_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M], OMinimal L M →
    ∀ {A D : Set M} {f : M → M}, A.Definable₂ L (UnaryGraph D f) →
    ∀ a b : WithBotTop M, a < b → openInterval a b ⊆ D →
    (∃ l, Approaches f l (fun p => ∃ t ∈ openInterval a b, ∀ x ∈ openInterval a t, p x)) ∧
    (∃ l, Approaches f l (fun p => ∃ t ∈ openInterval a b, ∀ x ∈ openInterval t b, p x))

end Specs.JointFoundations.FND03
