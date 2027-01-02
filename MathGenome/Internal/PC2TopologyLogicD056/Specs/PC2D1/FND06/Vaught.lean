import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces
import Mathlib.Topology.Algebra.Group.Basic

namespace PC2D1.FND06.Vaught
open Set TopologicalSpace
universe u v
variable {G : Type u} {X : Type v} [TopologicalSpace G] [SMul G X]

def T (U : Set G) (A : Set X) : Set X :=
  {x | ¬ IsMeagre ({g : G | g • x ∈ A} ∩ U)}

def S (U : Set G) (A : Set X) : Set X := (T U Aᶜ)ᶜ

namespace Expected
def transformType := {G : Type u} → {X : Type v} → [TopologicalSpace G] →
  [SMul G X] → Set G → Set X → Set X

def translate : Prop :=
  ∀ {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulAction G X] (U : Set G) (A : Set X) (h : G) (x : X),
    (h • x ∈ T U A ↔ x ∈ T ((· * h) '' U) A) ∧
    (h • x ∈ S U A ↔ x ∈ S ((· * h) '' U) A)

def measurable : Prop :=
  ∀ {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X]
    [StandardBorelSpace X] [MulAction G X],
    Measurable (fun p : G × X => p.1 • p.2) →
    ∀ {U : Set G}, IsOpen U → ∀ {A : Set X}, MeasurableSet A →
      MeasurableSet (T U A) ∧ MeasurableSet (S U A)

def refinement : Prop :=
  ∀ {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G] [m : MeasurableSpace X]
    [StandardBorelSpace X] [MulAction G X],
    Measurable (fun p : G × X => p.1 • p.2) →
    ∀ {D : Set (Set G)}, D.Countable → IsTopologicalBasis D →
    ∃ (r : TopologicalSpace X) (B : Set (Set X)),
      @PolishSpace X r ∧ @ZeroDimensionalSpace X r ∧ @borel X r = m ∧
      B.Countable ∧ @IsTopologicalBasis X r B ∧ (∀ A ∈ B, @IsClopen X r A) ∧
      univ ∈ B ∧ (∀ A ∈ B, Aᶜ ∈ B) ∧ (∀ A ∈ B, ∀ C ∈ B, A ∩ C ∈ B) ∧
      ∀ U ∈ D, ∀ A ∈ B, T U A ∈ B ∧ S U A ∈ B

end Expected
end PC2D1.FND06.Vaught
