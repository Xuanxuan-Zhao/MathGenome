import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_19
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SLocalTargetFlow

namespace JointTopology.OverFlow
open Whitney Control AmbientTubes ControlOver TargetFlow SmoothManifolds ModelData
  FiniteRegularityData MaximalFlowData Set
universe u v w z a b c d

/-- Read the velocity of a presented vector field in the original stratum charts. -/
def Represents {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} {A : Stratum S} (Q : Presentation A)
    (Z : VectorFieldData.SmoothField Q.bundle) (ξ : ∀ x, Tangent A.smooth x) : Prop :=
  ∀ γ s, Velocity Q Z γ s →
    ∀ e, ∀ he : e ∈ A.smooth.smoothStructure.val, ∀ hx : γ s ∈ e.source,
    ∃ v, tangentClass _ (γ s) e he hx v = ξ (γ s) ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (e (γ t)).val) s ∧
      HasDerivAt (fun t => (e (γ t)).val) v s

/-- Source existence for any target coordinate flow with the stratumwise
maximal-family and domain conclusions of localAssembly. -/
def existenceType : Prop :=
  ∀ {n m r : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold n k M} {R : Manifold m l N}
    {X : Set M} {Y : Set N} {ι : Type w} {κ : Type z}
    (D : Stratification S X ι) (E : Stratification R Y κ)
    (U : FullSystem.{u,w,a,b} D) (T : FullSystem.{v,z,c,d} E)
    (g : X → Y) (G : Along D E g) (ξ' : Fields D) (ξ : Fields E)
    (P : Set (Euclidean r)) (f : Y → P) (b₀ : Euclidean r)
    (H : ∀ j, Presentation (E.piece j))
    (W : ∀ j, VectorFieldData.SmoothField (H j).bundle)
    (Φ : ℝ × Y → Y),
    Continuous g → (∀ K : Set Y, IsCompact K → IsCompact (g ⁻¹' K)) →
    ControlledOver D E U T G ξ' ξ →
    (∀ j, Represents (H j) (W j) (ξ j)) →
    (∀ j, ∃ L : CurveFamily (E.piece j).carrier,
      IsMaximalFamily (W j) L ∧
      ∀ x s, (s ∈ (L.interval x).carrier ↔ (f (inclusion E j x)).val + s • b₀ ∈ P) ∧
        (s ∈ (L.interval x).carrier →
          Φ (s, inclusion E j x) = inclusion E j (L.curve x s))) →
    (∀ y s, (f y).val + s • b₀ ∈ P → (f (Φ (s,y))).val = (f y).val + s • b₀) →
    ∀ Q : ∀ i, Presentation (D.piece i),
    ∃ Z : ∀ i, VectorFieldData.SmoothField (Q i).bundle,
      (∀ i, Represents (Q i) (Z i) (ξ' i)) ∧
      ∀ i, ∃ F : CurveFamily (D.piece i).carrier,
        IsMaximalFamily (Z i) F ∧ IsOpen (flowDomain F) ∧
        (∀ q ∈ flowDomain F, FlowSmoothAt (Q i).atlas F q) ∧
        ∀ x, F.curve x 0 = x ∧
          ∀ s : ℝ, (s ∈ (F.interval x).carrier ↔
            (f (g (inclusion D i x))).val + s • b₀ ∈ P) ∧
          (s ∈ (F.interval x).carrier →
            g (inclusion D i (F.curve x s)) = Φ (s, g (inclusion D i x)) ∧
            (f (g (inclusion D i (F.curve x s)))).val = (f (g (inclusion D i x))).val + s • b₀ ∧
            (-s) ∈ (F.interval (F.curve x s)).carrier ∧ F.curve (F.curve x s) (-s) = x ∧
            ∀ t, (t ∈ (F.interval (F.curve x s)).carrier ↔ s + t ∈ (F.interval x).carrier) ∧
              (s + t ∈ (F.interval x).carrier → F.curve (F.curve x s) t = F.curve x (s + t)))

end JointTopology.OverFlow
