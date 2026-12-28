import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SNoEscape

namespace JointTopology.TargetFlow
open SmoothManifolds ModelData Whitney Control TangentBundleData MaximalFlowData Set
noncomputable section
universe u v w z
variable {n m : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n k M} {X : Set M} {ι : Type v}

/-- The boundaryless presentation used by M06.03. -/
structure Presentation (A : Stratum S) where
  atlas : Manifold A.dim .euclidean A.carrier
  toAtlas : IsSmooth A.smooth atlas id
  fromAtlas : IsSmooth atlas A.smooth id
  bundle : TangentBundleStructure atlas

def presentationType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} (A : Stratum S), Nonempty (Presentation A)

/-- Smooth curve germ representing the field vector at one time.
There is no differential equation away from that time. -/
def Velocity {A : Stratum S} (R : Presentation A) (Y : VectorFieldData.SmoothField R.bundle)
    (γ : ℝ → A.carrier) (s : ℝ) : Prop :=
  ContinuousAt γ s ∧
  ∀ e, ∀ he : e ∈ R.atlas.smoothStructure.val, ∀ h : γ s ∈ e.source,
    ContDiffAt ℝ (⊤ : ℕ∞) (fun u => (e (γ u)).val) s ∧
    HasDerivAt (fun u => (e (γ u)).val)
      (R.bundle.fiberCoordinates.equiv e he _ h (Y.val (γ s))) s

variable (D : Stratification S X ι) (T : System.{u,v,w,z} D)
  (R : ∀ i, Presentation (D.piece i))
  (Y : ∀ i, VectorFieldData.SmoothField (R i).bundle)
  (P : Set (Euclidean m)) (f : X → P) (b : Euclidean m)

/-- Differential equations of 8.9 and 8.11 tested on tangent vectors
represented by smooth germs in the M06.03 presentations. -/
def Lift : Prop :=
  (∀ i (γ : ℝ → (D.piece i).carrier) s, Velocity (R i) (Y i) γ s →
    HasDerivAt (fun u => (f (inclusion D i (γ u))).val) b s) ∧
  ∀ i hi, ∃ U : Set M, IsOpen U ∧ (D.piece i).carrier ⊆ U ∧ U ⊆ (T i hi).tube.domain ∧
    ∀ j, Incident X (D.piece i) (D.piece j) →
      ∀ (γ : ℝ → (D.piece j).carrier) s, (γ s).val ∈ U → Velocity (R j) (Y j) γ s →
        HasDerivAt (NoEscape.rad (T i hi).tube ∘ Subtype.val ∘ γ) 0 s ∧
        ∀ p, Velocity (R i) (Y i) (NoEscape.proj (T i hi).tube p ∘ Subtype.val ∘ γ) s

/-- Arbitrary constant direction and convex base, including b = e_j on an open box.
Properness is relative to P. -/
def existenceType : Prop :=
  ∀ {n m : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} {X : Set M} {ι : Type v}
    (D : Stratification S X ι) (T : System.{u,v,w,z} D)
    (R : ∀ i, Presentation (D.piece i))
    (Y : ∀ i, VectorFieldData.SmoothField (R i).bundle)
    (P : Set (Euclidean m)) (f : X → P) (b : Euclidean m),
    Convex ℝ P → (∀ K : Set P, IsCompact K → IsCompact (f ⁻¹' K)) →
    Lift D T R Y P f b →
    ∀ i, ∃ F : CurveFamily (D.piece i).carrier,
      IsMaximalFamily (Y i) F ∧ IsOpen (flowDomain F) ∧
      (∀ z ∈ flowDomain F, FlowSmoothAt (R i).atlas F z) ∧
      ∀ x, F.curve x 0 = x ∧
        ∀ s : ℝ, (s ∈ (F.interval x).carrier ↔ (f (inclusion D i x)).val + s • b ∈ P) ∧
        (s ∈ (F.interval x).carrier →
          (f (inclusion D i (F.curve x s))).val = (f (inclusion D i x)).val + s • b ∧
          (-s) ∈ (F.interval (F.curve x s)).carrier ∧ F.curve (F.curve x s) (-s) = x ∧
          ∀ t, (t ∈ (F.interval (F.curve x s)).carrier ↔ s + t ∈ (F.interval x).carrier) ∧
            (s + t ∈ (F.interval x).carrier → F.curve (F.curve x s) t = F.curve x (s + t)))
end
end JointTopology.TargetFlow
