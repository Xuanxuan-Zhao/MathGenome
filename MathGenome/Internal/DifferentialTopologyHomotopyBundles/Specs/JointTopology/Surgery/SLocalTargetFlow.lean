import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STargetExistence

namespace JointTopology.TargetFlow
open SmoothManifolds ModelData Whitney Control MaximalFlowData Set
universe u v w z

/-- Locally finite target flow of TOP02-8-A5. The final clause in each
stratum identifies the assembled map with every local solution through x
throughout their common domain, in particular on overlapping base boxes. -/
def localAssemblyType : Prop :=
  ∀ {n m : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} {X : Set M} {ι : Type v}
    (D : Stratification S X ι) (T : System.{u,v,w,z} D)
    (R : ∀ i, Presentation (D.piece i))
    (Y : ∀ i, VectorFieldData.SmoothField (R i).bundle)
    (P : Set (Euclidean m)) (f : X → P) (b : Euclidean m),
    Compatible D T f → Convex ℝ P →
    (∀ K : Set P, IsCompact K → IsCompact (f ⁻¹' K)) →
    Lift D T R Y P f b →
    ∃ Φ : ℝ × X → X,
      ContinuousOn Φ {q | (f q.2).val + q.1 • b ∈ P} ∧
      (∀ i, ∃ F : CurveFamily (D.piece i).carrier,
        IsMaximalFamily (Y i) F ∧ IsOpen (flowDomain F) ∧
        (∀ q ∈ flowDomain F, FlowSmoothAt (R i).atlas F q) ∧
        (∀ x s, (s ∈ (F.interval x).carrier ↔ (f (inclusion D i x)).val + s • b ∈ P) ∧
          (s ∈ (F.interval x).carrier →
            Φ (s, inclusion D i x) = inclusion D i (F.curve x s))) ∧
        ∀ (x : (D.piece i).carrier) (I : D13Unified.OpenTimeInterval)
          (γ : ℝ → (D.piece i).carrier), 0 ∈ I.carrier → γ 0 = x →
          IntegralCurveData.IsIntegralCurveOn (Y i) I.carrier γ →
          ∀ s ∈ I.carrier, (f (inclusion D i x)).val + s • b ∈ P →
            Φ (s, inclusion D i x) = inclusion D i (γ s)) ∧
      ∀ x, Φ (0,x) = x ∧ ∀ s : ℝ, (f x).val + s • b ∈ P →
        (f (Φ (s,x))).val = (f x).val + s • b ∧
        (f (Φ (s,x))).val + (-s) • b ∈ P ∧ Φ (-s, Φ (s,x)) = x ∧
        ∀ t : ℝ, ((f (Φ (s,x))).val + t • b ∈ P ↔ (f x).val + (s+t) • b ∈ P) ∧
          ((f x).val + (s+t) • b ∈ P → Φ (t, Φ (s,x)) = Φ (s+t,x))

end JointTopology.TargetFlow
