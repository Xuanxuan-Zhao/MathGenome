import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Vaught
import Mathlib.Topology.Algebra.MulAction

namespace PC2D1.FND06.Vaught
open Set TopologicalSpace Filter
universe u v

def generators {G : Type u} {X : Type v} [TopologicalSpace G] [SMul G X]
    (D : Set (Set G)) (B : Set (Set X)) : Set (Set X) :=
  {s | ∃ U ∈ D, ∃ A ∈ B, s = T U A}

def good (G : Type u) {X : Type v} [One G] [TopologicalSpace G] [SMul G X]
    (B : Set (Set X)) : Set X :=
  {x | ∀ A ∈ B, x ∈ A → ∀ U : Set G, IsOpen U → 1 ∈ U → x ∈ T U A}

def Expected.topology : Prop :=
  ∀ {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X]
    [τ : TopologicalSpace X] [PolishSpace X] [BorelSpace X] [MulAction G X],
    Measurable (fun p : G × X => p.1 • p.2) →
    ∀ {D : Set (Set G)} {B : Set (Set X)}, D.Countable → IsTopologicalBasis D →
    B.Countable → IsTopologicalBasis B → (∀ A ∈ B, IsClopen A) →
    (∀ A ∈ B, Aᶜ ∈ B) → (∀ U ∈ D, ∀ A ∈ B, T U A ∈ B ∧ S U A ∈ B) →
    let Y := good G B
    let domain : TopologicalSpace (G × Y) := inferInstance
    let σ := generateFrom (generators D B)
    let q : G × Y → X := fun p => p.1 • (p.2 : X)
    τ ≤ σ ∧ (∀ U : Set G, IsOpen U → ∀ A ∈ B, @IsOpen X σ (T U A)) ∧
    @SecondCountableTopology X σ ∧ @T1Space X σ ∧ @RegularSpace X σ ∧
    @ContinuousSMul G X _ _ σ ∧ @IsGδ X τ Y ∧
    (∀ x : X, ∀ᶠ g : G in residual G, g • x ∈ Y) ∧
    (∀ V : Set G, IsOpen V → ∀ A ∈ B,
      Set.image2 (fun g : G => fun x : X => g • x) V (A ∩ Y) =
        T (Inv.inv '' V) A) ∧
    @Continuous _ _ domain σ q ∧ Function.Surjective q ∧ @IsOpenMap _ _ domain σ q

end PC2D1.FND06.Vaught
