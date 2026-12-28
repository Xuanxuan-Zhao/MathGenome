import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrames
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.ClassicalGroups

open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL
open Specs.GeoEleven.MatrixModels Specs.GeoEleven.ClassicalGroups
open Specs.GeoEleven.SpecialIsometries Specs.GeoEleven.MatrixGL
open Topology

noncomputable section
namespace JointTopology.Bundles.BClassical.Contracts
open Frames
attribute [local instance] LieRing.ofAssociativeRing
local notation "Mat[" n "," K "]" => Matrix (Fin n) (Fin n) K

def positiveType : Prop := generalLinearType.{0} ∧ orthogonalType ∧ unitaryType

set_option backward.isDefEq.respectTransparency false in
def zeroType : Prop :=
  ∀ (K : Type) [RCLike K],
    (letI := matrixGLChartedSpace 0 K
     MatrixGroupGeometry (E := Mat[0,K]) (matrixValValue 0 K) (id : Mat[0,K] → Mat[0,K])) ∧
    ∀ (H : Subgroup (GLValue 0 K)) (L : LieSubalgebra ℝ Mat[0,K]),
      Subsingleton H ∧ ∃ c : ChartedSpace Mat[0,K] H,
        letI := c
        MatrixGroupGeometry (E := Mat[0,K]) (subgroupMatrixValValue H)
          (Subtype.val : L → Mat[0,K])

/- Applies to every matrix inclusion in MatrixGroupGeometry, in the same charts. -/
set_option backward.isDefEq.respectTransparency false in
def standardActionType : Prop :=
  ∀ (n : ℕ) (K E G : Type) [RCLike K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] (i : G →* Mat[n,K]),
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Mat[n,K]) ∞ i →
    ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,Std K n)) 𝓘(ℝ,Std K n) ∞
      (fun p : G × Std K n => (i p.1).mulVec p.2) ∧
    (∀ v, (i 1).mulVec v = v) ∧
    ∀ g h v, (i (g * h)).mulVec v = (i g).mulVec ((i h).mulVec v)

def framesType : Prop :=
  ∀ (n : ℕ) (K : Type) [RCLike K],
    ∃ e : GLValue n K ≃* GeneralLinear K n,
      IsHomeomorph e ∧ (∀ g v, e g v = (matrixValValue n K g).mulVec v) ∧
      ∀ g, g ∈ isometrySubgroupValue n K ↔ e g ∈ isometryGroup K n

def kernelType : Prop :=
  ∀ (n : ℕ) (K : Type) [RCLike K],
    let j := specialIsometryToIsometryValue n K
    let d := (Units.map Matrix.detMonoidHom).comp (isometrySubgroupValue n K).subtype
    j.range = d.ker ∧ IsClosed (Set.range j) ∧
      ∀ g, g ∈ j.range ↔ (subgroupMatrixValValue (isometrySubgroupValue n K) g).det = 1

def traceType : Prop :=
  ∀ (n : ℕ) (X : Mat[n,ℝ]), X ∈ skewSymmetric n ↔ X.transpose = -X ∧ X.trace = 0

end JointTopology.Bundles.BClassical.Contracts
