import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SOverExistence

namespace JointTopology.OverFlow
open Whitney Control AmbientTubes ControlOver TargetFlow SmoothManifolds ModelData
  MaximalFlowData Set Filter
open scoped Topology
universe u v w z a b c d

/-- The base map h is the composite fg. Only the stratumwise conclusions of
source existence and the control equations are required for this step. -/
def continuityStepType : Prop :=
  ∀ {n m r : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold n k M} {R : Manifold m l N}
    {X : Set M} {Y : Set N} {ι : Type w} {κ : Type z}
    (D : Stratification S X ι) (E : Stratification R Y κ)
    (U : FullSystem.{u,w,a,b} D) (T : FullSystem.{v,z,c,d} E)
    (g : X → Y) (G : Along D E g) (ξ' : Fields D) (ξ : Fields E)
    (P : Set (Euclidean r)) (h : X → P) (b₀ : Euclidean r)
    (Q : ∀ i, Presentation (D.piece i))
    (Z : ∀ i, VectorFieldData.SmoothField (Q i).bundle)
    (F : ∀ i, CurveFamily (D.piece i).carrier) (Ψ : ℝ × X → X),
    IsClosed X → IsOpen P → Continuous h →
    ControlledOver D E U T G ξ' ξ →
    (∀ i, Represents (Q i) (Z i) (ξ' i)) →
    (∀ i, IsMaximalFamily (Z i) (F i)) →
    (∀ i x s, s ∈ ((F i).interval x).carrier ↔
      (h (inclusion D i x)).val + s • b₀ ∈ P) →
    (∀ i x s, s ∈ ((F i).interval x).carrier →
      Ψ (s,inclusion D i x) = inclusion D i ((F i).curve x s)) →
    (∀ x s, (h x).val + s • b₀ ∈ P →
      (h (Ψ (s,x))).val = (h x).val + s • b₀ ∧ Ψ (-s,Ψ (s,x)) = x) →
    ∀ i, (∀ j, (D.piece i).dim < (D.piece j).dim →
      ∀ y t, (h (inclusion D j y)).val + t • b₀ ∈ P →
        ContinuousWithinAt Ψ {q | (h q.2).val + q.1 • b₀ ∈ P} (t,inclusion D j y)) →
    ∀ p : (D.piece i).carrier,
      (∀ t, (h (inclusion D i p)).val + t • b₀ ∈ P →
        ContinuousAt Ψ (t,inclusion D i p)) ∧
      ∀ I : Set ℝ, IsCompact I → OrdConnected I → 0 ∈ interior I →
        I ⊆ ((F i).interval p).carrier →
        ∀ K : Set (D.piece i).carrier, IsCompact K →
        MapsTo ((F i).curve p) I (interior K) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ, 0 < c → c ≤ δ →
          IsCompact (NoEscape.subdisk (allTubes D U i).tube K c) ∧
          ∀ᶠ x in 𝓝 (inclusion D i p), ∀ t ∈ I,
            (h x).val + t • b₀ ∈ P ∧
            (Ψ (t,x)).val ∈ NoEscape.subdisk (allTubes D U i).tube K c

end JointTopology.OverFlow
