import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Smooth
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.LocallyFinite

/-! TOP02-8.1. Tangents and secants in ambient coordinates. -/
namespace JointTopology.Whitney
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.FiniteRegularityData
open Filter Topology
noncomputable section
universe u v

variable {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n k M} {X : Set M} {ι : Type v}

/-- The subtype carries its induced topology. One dimension is used even
when the stratum has several components. -/
structure Stratum (S : Manifold n k M) where
  carrier : Set M
  nonempty : carrier.Nonempty
  locallyClosed : IsLocallyClosed carrier
  dim : ℕ
  kind : ModelKind
  smooth : Manifold dim kind carrier
  noBoundary : IsBoundaryless smooth
  embedded : IsSmoothEmbedding smooth S Subtype.val

/-- Closure relative to X, written as an ambient set. -/
def relativeClosure (X B : Set M) : Set M := X ∩ closure B

def Incident (X : Set M) (A B : Stratum S) : Prop :=
  A.carrier ≠ B.carrier ∧ (A.carrier ∩ relativeClosure X B.carrier).Nonempty

/-- Local finiteness is tested at points of the partitioned space X. -/
structure Stratification (S : Manifold n k M) (X : Set M) (ι : Type v) where
  noBoundary : IsBoundaryless S
  locallyClosed : IsLocallyClosed X
  piece : ι → Stratum S
  cover : (⋃ i, (piece i).carrier) = X
  disjoint : Pairwise fun i j => Disjoint (piece i).carrier (piece j).carrier
  locallyFinite : LocallyFinite (fun i => {x : X | x.val ∈ (piece i).carrier})
  frontier : ∀ i j, Incident X (piece i) (piece j) →
    (piece i).carrier ⊆ relativeClosure X (piece j).carrier \ (piece j).carrier ∧
    (piece i).dim < (piece j).dim

abbrev Plane (n : ℕ) := Submodule ℝ (EuclideanSpace ℝ (Fin n))

/-- Operator norm convergence of the orthogonal projection matrices. -/
def PlaneLimit (P : ℕ → Plane n) (Q : Plane n) : Prop :=
  Tendsto (fun i => (P i).starProjection) atTop (𝓝 Q.starProjection)

def coords (c : ModelChart n k M) (x : M) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (c x).val

/-- In an ambient chart containing x, take the image of the differential
of inclusion, using a stratum chart at x and Euclidean target coordinates. -/
def tangentPlane (c : ModelChart n k M) (A : Stratum S) (x : A.carrier) : Plane n :=
  let e := Classical.choose (A.smooth.smoothStructure.property.1.1 x)
  let L := chartDerivative e c Subtype.val x
  (LinearMap.range L.toLinearMap).map (WithLp.linearEquiv 2 ℝ (Euclidean n)).symm.toLinearMap

def secant (c : ModelChart n k M) (a b : M) : Plane n :=
  Submodule.span ℝ {coords c b - coords c a}

/-- Common hypotheses for the upper sequence. Only its tail needs to
lie in the chart, as the limit point belongs to the open source. -/
def TangentLimit (c : ModelChart n k M) (B : Stratum S) (a : M)
    (b : ℕ → B.carrier) (τ : Plane n) : Prop :=
  Tendsto (fun i => (b i).val) atTop (𝓝 a) ∧
  PlaneLimit (fun i => tangentPlane c B (b i)) τ

/-- Chartwise test (a), used for incident A < B at a in the chart. -/
def ConditionA (c : ModelChart n k M) (A B : Stratum S) (a : A.carrier) : Prop :=
  ∀ (b : ℕ → B.carrier) (τ : Plane n), TangentLimit c B a.val b τ →
    tangentPlane c A a ≤ τ

/-- Chartwise test (b) with both endpoints varying. -/
def ConditionB (c : ModelChart n k M) (A B : Stratum S) (a : A.carrier) : Prop :=
  ∀ (b : ℕ → B.carrier) (τ : Plane n), TangentLimit c B a.val b τ →
    ∀ (p : ℕ → A.carrier), Tendsto (fun i => (p i).val) atTop (𝓝 a.val) →
      ∀ ℓ : Plane n, PlaneLimit (fun i => secant c (p i).val (b i).val) ℓ → ℓ ≤ τ

def IsWhitney (D : Stratification S X ι) : Prop :=
  ∀ i j, Incident X (D.piece i) (D.piece j) →
    ∀ a : (D.piece i).carrier, ∀ c ∈ S.smoothStructure.val, a.val ∈ c.source →
      ConditionA c (D.piece i) (D.piece j) a ∧ ConditionB c (D.piece i) (D.piece j) a

namespace Contracts

def StratumType :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M], Manifold n k M → Type u
def StratumValue : StratumType := @JointTopology.Whitney.Stratum

def relativeClosureType :=
  ∀ {M : Type u} [TopologicalSpace M], Set M → Set M → Set M
def relativeClosureValue : relativeClosureType := @JointTopology.Whitney.relativeClosure

def IncidentType :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M], ∀ {S : Manifold n k M}, Set M → Stratum S → Stratum S → Prop
def IncidentValue : IncidentType := @JointTopology.Whitney.Incident

def StratificationType :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M], Manifold n k M → Set M → Type v → Type (max u v)
def StratificationValue : StratificationType := @JointTopology.Whitney.Stratification

def PlaneLimitType :=
  ∀ {n : ℕ}, (ℕ → Plane n) → Plane n → Prop
def PlaneLimitValue : PlaneLimitType := @JointTopology.Whitney.PlaneLimit

def coordsType :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M], ModelChart n k M → M → EuclideanSpace ℝ (Fin n)
def coordsValue : coordsType := @JointTopology.Whitney.coords

def tangentPlaneType :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M], ∀ {S : Manifold n k M}, ModelChart n k M → ∀ A : Stratum S, A.carrier → Plane n
def tangentPlaneValue : tangentPlaneType := @JointTopology.Whitney.tangentPlane

def secantType :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M], ModelChart n k M → M → M → Plane n
def secantValue : secantType := @JointTopology.Whitney.secant

def TangentLimitType :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M], ∀ {S : Manifold n k M}, ModelChart n k M → ∀ B : Stratum S, M → (ℕ → B.carrier) → Plane n → Prop
def TangentLimitValue : TangentLimitType := @JointTopology.Whitney.TangentLimit

def ConditionAType :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M], ∀ {S : Manifold n k M}, ModelChart n k M → ∀ (A _B : Stratum S), A.carrier → Prop
def ConditionAValue : ConditionAType := @JointTopology.Whitney.ConditionA

def ConditionBType :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M], ∀ {S : Manifold n k M}, ModelChart n k M → ∀ (A _B : Stratum S), A.carrier → Prop
def ConditionBValue : ConditionBType := @JointTopology.Whitney.ConditionB

def IsWhitneyType :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M], ∀ {S : Manifold n k M}, ∀ {X : Set M} {ι : Type v}, Stratification S X ι → Prop
def IsWhitneyValue : IsWhitneyType := @JointTopology.Whitney.IsWhitney

end Contracts
end
end JointTopology.Whitney
