import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SOverContinuityStep
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_11

namespace JointTopology.OverFlow
open Whitney Control AmbientTubes ControlOver TargetFlow SmoothManifolds ModelData
  FiniteRegularityData MaximalFlowData Set
universe u v w z a b c d

/-- Joint flow on its exact domain, agreeing with the smooth maximal flows
of the given field on each stratum. Values outside the domain are arbitrary. -/
def Assembled {n r : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} {X : Set M} {ι : Type w}
    (D : Stratification S X ι) (ξ : Fields D)
    (P : Set (Euclidean r)) (h : X → P) (b₀ : Euclidean r)
    (Ψ : ℝ × X → X) : Prop :=
  ContinuousOn Ψ {q | (h q.2).val + q.1 • b₀ ∈ P} ∧
  (∀ i, ∃ Q : Presentation (D.piece i),
    ∃ Z : VectorFieldData.SmoothField Q.bundle, Represents Q Z (ξ i) ∧
    ∃ F : CurveFamily (D.piece i).carrier,
      IsMaximalFamily Z F ∧ IsOpen (flowDomain F) ∧
      (∀ q ∈ flowDomain F, FlowSmoothAt Q.atlas F q) ∧
      ∀ x s, (s ∈ (F.interval x).carrier ↔ (h (inclusion D i x)).val + s • b₀ ∈ P) ∧
        (s ∈ (F.interval x).carrier →
          Ψ (s,inclusion D i x) = inclusion D i (F.curve x s))) ∧
  ∀ x, Ψ (0,x) = x ∧ ∀ s : ℝ, (h x).val + s • b₀ ∈ P →
    (h (Ψ (s,x))).val = (h x).val + s • b₀ ∧
    (h (Ψ (s,x))).val + (-s) • b₀ ∈ P ∧ Ψ (-s,Ψ (s,x)) = x ∧
    ∀ t : ℝ, ((h (Ψ (s,x))).val + t • b₀ ∈ P ↔ (h x).val + (s+t) • b₀ ∈ P) ∧
      ((h x).val + (s+t) • b₀ ∈ P → Ψ (t,Ψ (s,x)) = Ψ (s+t,x))

/-- TOP02-8-A5 for any constant direction on an open convex base.
Only the field equations of control over g are needed on the source. -/
def overAssemblyType : Prop :=
  ∀ {n m r : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold n k M} {R : Manifold m l N}
    {X : Set M} {Y : Set N} {ι : Type w} {κ : Type z}
    (D : Stratification S X ι) (E : Stratification R Y κ)
    (U : FullSystem.{u,w,a,b} D) (T : FullSystem.{v,z,c,d} E)
    (g : X → Y) (G : Along D E g) (ξ' : Fields D) (ξ : Fields E)
    (P : Set (Euclidean r)) (f : Y → P) (b₀ : Euclidean r),
    IsClosed X → IsOpen P → Convex ℝ P →
    Continuous f → (∀ K : Set P, IsCompact K → IsCompact (f ⁻¹' K)) →
    Continuous g → (∀ K : Set Y, IsCompact K → IsCompact (g ⁻¹' K)) →
    Compatible E (toControl E T) f → ControlledOver D E U T G ξ' ξ →
    (∀ j (x : (E.piece j).carrier),
      ∃ e, ∃ he : e ∈ (E.piece j).smooth.smoothStructure.val, ∃ hx : x ∈ e.source,
      ∃ v L, tangentClass _ x e he hx v = ξ j x ∧
        HasCoordinateDerivative e (fun y => (f (inclusion E j y)).val) x L ∧ L v = b₀) →
    ∃ (Φ : ℝ × Y → Y) (Ψ : ℝ × X → X),
      Assembled E ξ P f b₀ Φ ∧ Assembled D ξ' P (f ∘ g) b₀ Ψ ∧
      ∀ x s, (f (g x)).val + s • b₀ ∈ P → g (Ψ (s,x)) = Φ (s,g x)

end JointTopology.OverFlow
