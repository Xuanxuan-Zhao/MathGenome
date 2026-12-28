import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STargetExistence

namespace JointTopology.TargetFlow
open SmoothManifolds ModelData Whitney Control MaximalFlowData Set
universe u v w z

/-- TOP02-8.11 for any constant direction on a convex base.
The field and control equations use the smooth presentations of STargetExistence. -/
def assemblyType : Prop :=
  ∀ {n m : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} {X : Set M} {ι : Type v}
    (D : Stratification S X ι) (T : System.{u,v,w,z} D)
    (R : ∀ i, Presentation (D.piece i))
    (Y : ∀ i, VectorFieldData.SmoothField (R i).bundle)
    (P : Set (Euclidean m)) (f : X → P) (b : Euclidean m),
    Finite ι → Compatible D T f → Convex ℝ P →
    (∀ K : Set P, IsCompact K → IsCompact (f ⁻¹' K)) →
    Lift D T R Y P f b →
    ∃ Φ : ℝ × X → X,
      ContinuousOn Φ {q | (f q.2).val + q.1 • b ∈ P} ∧
      (∀ i, ∃ F : CurveFamily (D.piece i).carrier,
        IsMaximalFamily (Y i) F ∧ IsOpen (flowDomain F) ∧
        (∀ q ∈ flowDomain F, FlowSmoothAt (R i).atlas F q) ∧
        ∀ x s, (s ∈ (F.interval x).carrier ↔ (f (inclusion D i x)).val + s • b ∈ P) ∧
          (s ∈ (F.interval x).carrier →
            Φ (s, inclusion D i x) = inclusion D i (F.curve x s))) ∧
      ∀ x, Φ (0,x) = x ∧ ∀ s : ℝ, (f x).val + s • b ∈ P →
        (f (Φ (s,x))).val = (f x).val + s • b ∧
        (f (Φ (s,x))).val + (-s) • b ∈ P ∧ Φ (-s, Φ (s,x)) = x ∧
        ∀ t : ℝ, ((f (Φ (s,x))).val + t • b ∈ P ↔ (f x).val + (s+t) • b ∈ P) ∧
          ((f x).val + (s+t) • b ∈ P → Φ (t, Φ (s,x)) = Φ (s+t,x))

open FiniteRegularityData

/-- Realize the given quotient field in any boundaryless presentation.
The constant base differential is tested in one original chart per point,
using ambient coordinates on the open box. -/
def realizeLiftType : Prop :=
  ∀ {n m : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} {X : Set M} {ι : Type v}
    (D : Stratification S X ι) (T : System.{u,v,w,z} D)
    (ξ : Fields D) (P : Set (Euclidean m)) (f : X → P) (b : Euclidean m),
    Controlled D T ξ →
    (∀ i (x : (D.piece i).carrier),
      ∃ e, ∃ he : e ∈ (D.piece i).smooth.smoothStructure.val, ∃ hx : x ∈ e.source,
      ∃ v L, tangentClass _ x e he hx v = ξ i x ∧
        HasCoordinateDerivative e (fun y => (f (inclusion D i y)).val) x L ∧ L v = b) →
    ∀ R : ∀ i, Presentation (D.piece i),
    ∃ Y : ∀ i, VectorFieldData.SmoothField (R i).bundle,
      Lift D T R Y P f b ∧
      ∀ i γ s, Velocity (R i) (Y i) γ s →
        ∀ e, ∀ he : e ∈ (D.piece i).smooth.smoothStructure.val, ∀ hx : γ s ∈ e.source,
        ∃ v, tangentClass _ (γ s) e he hx v = ξ i (γ s) ∧
          ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (e (γ t)).val) s ∧
          HasDerivAt (fun t => (e (γ t)).val) v s

end JointTopology.TargetFlow
