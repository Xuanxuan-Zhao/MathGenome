import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_1

/-! TOP02-8.5 and the weaker map hypothesis of TOP02-8-A5. -/
namespace JointTopology.Whitney
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.FiniteRegularityData
open Filter Topology
noncomputable section
universe u v w z

variable {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold n k M} {T : Manifold m l N}
  {X : Set M} {Y : Set N} {ι : Type w} {κ : Type z}

/-- A single target for each whole piece. Distinct pieces may have the
same target. Only the differential of each restriction must be onto. -/
def IsStratifiedMap (D : Stratification S X ι) (E : Stratification T Y κ)
    (f : M → N) : Prop :=
  IsSmooth S T f ∧ ∀ i, ∃ j,
    ∃ r : (D.piece i).carrier → (E.piece j).carrier,
      (∀ x, (r x).val = f x.val) ∧
      IsSmooth (D.piece i).smooth (E.piece j).smooth r ∧
      MapClassData.IsSubmersion (D.piece i).smooth (E.piece j).smooth r

/-- The map in 8-A5 lives on the subsets themselves. -/
def IsContinuousStratumwiseSmooth (D : Stratification S X ι) (E : Stratification T Y κ)
    (g : X → Y) : Prop :=
  Continuous g ∧ ∀ i, ∃ j,
    ∃ r : (D.piece i).carrier → (E.piece j).carrier,
      (∀ x, (r x).val = (g ⟨x.val, D.cover.subset (Set.mem_iUnion.mpr ⟨i, x.property⟩)⟩).val) ∧
      IsSmooth (D.piece i).smooth (E.piece j).smooth r

/-- For the restriction r to A with target stratum P, push its kernel
through the inclusion in the same source coordinates used for tangentPlane. -/
def fiberPlane (c : ModelChart n k M) (A : Stratum S) (P : Stratum T)
    (r : A.carrier → P.carrier) (x : A.carrier) : Plane n :=
  let e := Classical.choose (A.smooth.smoothStructure.property.1.1 x)
  let d := Classical.choose (P.smooth.smoothStructure.property.1.1 (r x))
  let K := LinearMap.ker (chartDerivative e d r x).toLinearMap
  let L := chartDerivative e c Subtype.val x
  (K.map L.toLinearMap).map (WithLp.linearEquiv 2 ℝ (Euclidean n)).symm.toLinearMap

/-- Chartwise test at a lower point, with the two restrictions explicit. -/
def ConditionAf (c : ModelChart n k M) (A B : Stratum S) (P Q : Stratum T)
    (r : A.carrier → P.carrier) (s : B.carrier → Q.carrier) (a : A.carrier) : Prop :=
  ∀ (b : ℕ → B.carrier) (K : Plane n),
    Tendsto (fun i => (b i).val) atTop (𝓝 a.val) →
    PlaneLimit (fun i => fiberPlane c B Q s (b i)) K →
    fiberPlane c A P r a ≤ K

/-- Apply the test to the actual restrictions of f on every incident pair. -/
def IsThomMap (D : Stratification S X ι) (E : Stratification T Y κ)
    (f : M → N) : Prop :=
  IsStratifiedMap D E f ∧
  ∀ i j, Incident X (D.piece i) (D.piece j) →
    ∀ p q (r : (D.piece i).carrier → (E.piece p).carrier)
      (s : (D.piece j).carrier → (E.piece q).carrier),
      (∀ x, (r x).val = f x.val) → (∀ x, (s x).val = f x.val) →
      ∀ a : (D.piece i).carrier, ∀ c ∈ S.smoothStructure.val, a.val ∈ c.source →
        ConditionAf c (D.piece i) (D.piece j) (E.piece p) (E.piece q) r s a

namespace Contracts

def IsStratifiedMapType :=
  ∀ {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N], ∀ {S : Manifold n k M} {T : Manifold m l N},
    ∀ {X : Set M} {Y : Set N} {ι : Type w} {κ : Type z},
    Stratification S X ι → Stratification T Y κ → (M → N) → Prop
def IsStratifiedMapValue : IsStratifiedMapType := @JointTopology.Whitney.IsStratifiedMap

def IsContinuousStratumwiseSmoothType :=
  ∀ {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N], ∀ {S : Manifold n k M} {T : Manifold m l N},
    ∀ {X : Set M} {Y : Set N} {ι : Type w} {κ : Type z},
    Stratification S X ι → Stratification T Y κ → (X → Y) → Prop
def IsContinuousStratumwiseSmoothValue : IsContinuousStratumwiseSmoothType := @JointTopology.Whitney.IsContinuousStratumwiseSmooth

def fiberPlaneType :=
  ∀ {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N], ∀ {S : Manifold n k M} {T : Manifold m l N},
    ModelChart n k M → ∀ (A : Stratum S) (P : Stratum T),
    (A.carrier → P.carrier) → A.carrier → Plane n
def fiberPlaneValue : fiberPlaneType := @JointTopology.Whitney.fiberPlane

def ConditionAfType :=
  ∀ {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N], ∀ {S : Manifold n k M} {T : Manifold m l N},
    ModelChart n k M → ∀ (A B : Stratum S) (P Q : Stratum T),
    (A.carrier → P.carrier) → (B.carrier → Q.carrier) → A.carrier → Prop
def ConditionAfValue : ConditionAfType := @JointTopology.Whitney.ConditionAf

def IsThomMapType :=
  ∀ {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N], ∀ {S : Manifold n k M} {T : Manifold m l N},
    ∀ {X : Set M} {Y : Set N} {ι : Type w} {κ : Type z},
    Stratification S X ι → Stratification T Y κ → (M → N) → Prop
def IsThomMapValue : IsThomMapType := @JointTopology.Whitney.IsThomMap

end Contracts
end
end JointTopology.Whitney
