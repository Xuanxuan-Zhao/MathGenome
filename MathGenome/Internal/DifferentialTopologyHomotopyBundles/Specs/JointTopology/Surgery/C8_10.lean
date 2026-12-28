import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SBaseLiftStep

namespace JointTopology.Control
open Whitney SmoothManifolds ModelData
universe u v w z t

/-- TOP02-8.10. Every smooth base field has a controlled lift. -/
def controlledLiftSpec : Prop :=
  ∀ {n m : ℕ} {k l : ModelKind} {M : Type u} [TopologicalSpace M]
    {P : Type t} [TopologicalSpace P] {S : Manifold n k M} {X : Set M} {ι : Type v}
    (D : Stratification S X ι) (T : System.{u,v,w,z} D)
    (Q : Manifold m l P) (f : X → P), CompatibleTubeData D T Q f →
    ∀ b, SmoothField Q b → ∃ a : Fields D, Controlled D T a ∧
      ∀ j x, Push (D.piece j).smooth Q (f ∘ inclusion D j) x (a j x) b

end JointTopology.Control
