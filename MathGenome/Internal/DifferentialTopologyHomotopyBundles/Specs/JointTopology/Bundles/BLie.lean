import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Smooth
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.LieBracket
import Mathlib.Topology.Algebra.Group.Defs

/-! TOP-06, Chapters 1 and 5. The topology on the group is the topology
of the manifold itself. The Euclidean model has empty model face. -/
namespace JointTopology.Bundles
open SmoothManifolds SmoothManifolds.LieBracketData SmoothManifolds.LieBrackets
noncomputable section
universe u

variable {n : ℕ} {G : Type u} [TopologicalSpace G] [Group G]
  (S : JointTopology.Manifold n .euclidean G)

/-- Multiplication on the product atlas and inversion are smooth.
Hausdorffness and second countability are in S.topologicalManifold. -/
abbrev LieStructure := LieGroupStructure S

/-- H carries the subtype topology and the restricted group operations. -/
def IsClosedLieSubgroup (_A : LieStructure S) (H : Subgroup G) {m : ℕ}
    (T : JointTopology.Manifold m .euclidean H) (_B : LieStructure T) : Prop :=
  IsClosed (H : Set G) ∧ IsSmoothEmbedding T S (fun x => x.val)

/-- Use the derivation realization of the identity fiber for vector fields. -/
abbrev LieFiber := TangentData.TangentSpace S (1 : G)

/-- The comparison with the shared coordinate quotient agrees in all charts. -/
def fiberComparison (F : FiniteRegularityData.FiberModel S.smoothStructure.val (1 : G)) :
    letI := F.group
    letI := F.module
    JointTopology.Tangent S (1 : G) ≃ₗ[ℝ] LieFiber S :=
  Classical.choose (FiniteRegularity.smooth_compatibility S 1 F)

/-- Evaluate the commutator of the two left-invariant extensions at 1. -/
def leftBracket (A : LieStructure S) (v w : LieFiber S) : LieFiber S :=
  let B := Classical.choice (TangentBundle.exists_bundle S)
  let e := Classical.choose (leftInvariant_correspondence S B A)
  let b := Classical.choose (bracket_exists S B).exists
  (b (e v).val (e w).val).val 1

theorem conjugation_smooth (A : LieStructure S) (g : G) :
    JointTopology.IsSmooth S S (fun x => g * x * g⁻¹) := by
  have comp {f k : G → G} (hf : JointTopology.IsSmooth S S f)
      (hk : JointTopology.IsSmooth S S k) : JointTopology.IsSmooth S S (k ∘ f) :=
    manifoldContDiff_comp ⊤ _ _ _ S.smoothStructure.property.1.1 f k hf hk
  have h := left_translation_smooth A g
  have h' := comp (comp (comp A.inversion_smooth h) A.inversion_smooth) h
  simpa only [Function.comp_def, mul_inv_rev, inv_inv, mul_assoc] using h'

/-- The differential of x ↦ g x g⁻¹, transported along g 1 g⁻¹ = 1. -/
def Ad (A : LieStructure S) (g : G) : LieFiber S →ₗ[ℝ] LieFiber S :=
  let L := Classical.choose
    (differential_exists S S (fun x => g * x * g⁻¹) (conjugation_smooth S A g) 1).exists
  Eq.rec (motive := fun y _ => LieFiber S →ₗ[ℝ] TangentData.TangentSpace S y)
    L (show g * 1 * g⁻¹ = 1 by simp)

namespace Contracts

def LieStructureType :=
  ∀ {n : ℕ} {G : Type u} [TopologicalSpace G] [Group G]
    (_S : JointTopology.Manifold n .euclidean G), Type u

def LieStructureValue : LieStructureType := @LieStructure

def underlyingGroupType :=
  ∀ {n : ℕ} {G : Type u} [TopologicalSpace G] [Group G]
    (S : JointTopology.Manifold n .euclidean G), LieStructure S → IsTopologicalGroup G

def IsClosedLieSubgroupType :=
  ∀ {n : ℕ} {G : Type u} [TopologicalSpace G] [Group G]
    (S : JointTopology.Manifold n .euclidean G), LieStructure S → ∀ (H : Subgroup G) {m : ℕ}
      (T : JointTopology.Manifold m .euclidean H), LieStructure T → Prop

def IsClosedLieSubgroupValue : IsClosedLieSubgroupType := @IsClosedLieSubgroup

def LieFiberType :=
  ∀ {n : ℕ} {G : Type u} [TopologicalSpace G] [Group G]
    (_S : JointTopology.Manifold n .euclidean G), Type u

def LieFiberValue : LieFiberType := @LieFiber

def fiberComparisonType :=
  ∀ {n : ℕ} {G : Type u} [TopologicalSpace G] [Group G]
    (S : JointTopology.Manifold n .euclidean G), ∀ (F : FiniteRegularityData.FiberModel S.smoothStructure.val (1 : G)),
      letI := F.group
      letI := F.module
      JointTopology.Tangent S (1 : G) ≃ₗ[ℝ] LieFiber S

def fiberComparisonValue : fiberComparisonType := @fiberComparison

def leftBracketType :=
  ∀ {n : ℕ} {G : Type u} [TopologicalSpace G] [Group G]
    (S : JointTopology.Manifold n .euclidean G), LieStructure S → LieFiber S → LieFiber S → LieFiber S

def leftBracketValue : leftBracketType := @leftBracket

def AdType :=
  ∀ {n : ℕ} {G : Type u} [TopologicalSpace G] [Group G]
    (S : JointTopology.Manifold n .euclidean G), LieStructure S → G → (LieFiber S →ₗ[ℝ] LieFiber S)

def AdValue : AdType := @Ad

def emptyBoundaryType :=
  ∀ {n : ℕ} {G : Type u} [TopologicalSpace G]
    (S : JointTopology.Manifold n .euclidean G), IsBoundaryless S

end Contracts
end
end JointTopology.Bundles
