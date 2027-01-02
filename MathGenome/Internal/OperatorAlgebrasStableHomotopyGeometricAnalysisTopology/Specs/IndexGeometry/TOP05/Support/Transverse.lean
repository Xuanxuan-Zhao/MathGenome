import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Transverse
import Mathlib.LinearAlgebra.Isomorphisms
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.Frames

open JointTopology SmoothManifolds
  SmoothManifolds.DifferentialData Set Filter Topology
namespace IndexGeometry.TOP05.TransverseSpec

variable {m n k : ℕ} {a b c : ModelKind} {M N : Type}
  [TopologicalSpace M] [TopologicalSpace N]
  (S : Manifold m a M) (T : Manifold n b N) {s : Set N}
  (R : Manifold k c s)

def InducesNormalIso {A B D E : Type}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup D] [Module ℝ D] [AddCommGroup E] [Module ℝ E]
    (L : A →ₗ[ℝ] B) (I : D →ₗ[ℝ] B) (K : E →ₗ[ℝ] A) : Prop :=
  ∃ e : (A ⧸ LinearMap.range K) ≃ₗ[ℝ] (B ⧸ LinearMap.range I),
    ∀ v, e ((LinearMap.range K).mkQ v) = (LinearMap.range I).mkQ (L v)

/-- Smooth matrices for the ambient linear maps presenting a map on
quotient bundles. The chart coordinates are those of actual derivations. -/
def SmoothMatrices (g : M → N) : Prop :=
  ∀ e ∈ S.smoothStructure.val, ∀ d ∈ T.smoothStructure.val,
    ∃ J : M → ModelData.Euclidean m →L[ℝ] ModelData.Euclidean n,
    ∀ x ∈ e.source, g x ∈ d.source →
      FrameData.VectorSmoothAt S.smoothStructure.val J x ∧
      ∀ L, IsDifferential S T g x L →
      ∀ E F, IsChartCoordinates S x e E → IsChartCoordinates T (g x) d F →
      ∀ v, F (L v) = J x (E v)

/-- The two quotient normal spaces are identified by the actual differential. -/
def NormalImage (g : M → N) : Prop :=
  IsCompact (g ⁻¹' s) ∧
  (m < n - k → g ⁻¹' s = ∅) ∧
  ∃ P : Manifold (m - (n - k)) a (g ⁻¹' s),
    IsSmoothEmbedding P S Subtype.val ∧
    boundary P = Subtype.val ⁻¹' boundary S ∧
    ((g ⁻¹' s).Nonempty → k ≤ n ∧ n - k ≤ m) ∧
    IsSmooth P R (fun p => ⟨g p.val,p.property⟩) ∧
    SmoothMatrices S T g ∧ SmoothMatrices R T Subtype.val ∧
    SmoothMatrices P S Subtype.val ∧
    ∀ p : g ⁻¹' s,
      ∃ (L : TangentData.TangentSpace S p.val →ₗ[ℝ] TangentData.TangentSpace T (g p.val))
        (I : TangentData.TangentSpace R ⟨g p.val, p.property⟩ →ₗ[ℝ] TangentData.TangentSpace T (g p.val))
        (K : TangentData.TangentSpace P p →ₗ[ℝ] TangentData.TangentSpace S p.val),
        IsDifferential S T g p.val L ∧
        IsDifferential R T Subtype.val ⟨g p.val, p.property⟩ I ∧
        IsDifferential P S Subtype.val p K ∧
        InducesNormalIso (A := TangentData.TangentSpace S p.val) (B := TangentData.TangentSpace T (g p.val))
          (D := TangentData.TangentSpace R ⟨g p.val, p.property⟩) (E := TangentData.TangentSpace P p) L I K

/-- Work directly on the open source of the target chart. C may be the
closed end collars in a cylinder. O controls the entire deformation.
The auxiliary globally smooth map represents the endpoint germ at all
hits, including on the boundary. -/
def localRelative : Prop :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N) {s : Set N} (R : Manifold k c s),
    IsBoundaryless T → IsClosed s → IsBoundaryless R → IsSmoothEmbedding R T Subtype.val →
    ∀ (f : M → N) (C U : Set M) (O : Set (M × N)),
    Continuous f → IsCompact (f ⁻¹' s) → IsClosed C →
    (∃ D, IsOpen D ∧ C ∩ f ⁻¹' s ⊆ D ∧ MapData.ManifoldSmoothOn
      S.smoothStructure.val T.smoothStructure.val f D) →
    IsTransverseOn S T R f C → IsBoundaryTransverseOn S T R f C →
    IsOpen U → f ⁻¹' s ⊆ U → IsOpen O → (∀ x, (x,f x) ∈ O) →
    ∃ (H : unitInterval × M → N) (K V : Set M) (g : M → N),
      Continuous H ∧ (∀ x, H (0,x) = f x) ∧
      (∀ t x, (x,H (t,x)) ∈ O) ∧ IsCompact K ∧ K ⊆ U ∧
      (∀ t x, x ∉ K ∨ x ∈ C → H (t,x) = f x) ∧
      IsOpen V ∧ V ⊆ U ∧ f ⁻¹' s ⊆ V ∧
      (∀ t x, H (t,x) ∈ s → x ∈ V) ∧
      EqOn (fun x => H (1,x)) g V ∧ g ⁻¹' s ⊆ V ∧
      IsSmooth S T g ∧ IsTransverse S T R g ∧ IsBoundaryTransverse S T R g ∧
      NormalImage S T R g
end IndexGeometry.TOP05.TransverseSpec
