import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DSmoothBundle
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DCoordinates

namespace JointTopology.TangentContracts
open SmoothManifolds ModelData AtlasData BundleData BundleOperationsData
  TangentBundleData DifferentialData Filter
noncomputable section
universe u v w

def tangentType : Prop :=
  Specs.SmoothManifolds.Tangent.Bundle.tangentBundle_existsType.{u} ∧
  Specs.SmoothManifolds.Ch05.BundleOperations.exists_tangentRealizationType.{u}

def cotangentType : Prop :=
  Specs.SmoothManifolds.Ch05.BundleOperations.exists_cotangentType.{u}

def normalType : Prop :=
  Specs.SmoothManifolds.Ch05.BundleOperations.exists_normalType.{u}

def coordinatesType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold m a M} (C : CotangentBundle S),
    letI := C.realization.space.topology
    letI := C.dual.space.topology
    ∀ (c : TangentIndex S) (p : M) (hp : p ∈ c.val.source)
      (l : CotangentFiber S p) (j : Fin m),
      (C.dual.space.bundle.trivialization c ⟨p,l⟩).2 j =
        l ((C.tangent.fiberCoordinates.equiv c.val c.property p hp).symm (Pi.single j 1))

def differentialType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold m a M} {T : Manifold n b N}
    {B : TangentBundleStructure S} {D : TangentBundleStructure T}
    (R : TangentRealization B) (Q : TangentRealization D)
    (f : M → N), IsSmooth S T f →
    letI := R.space.topology
    letI := Q.space.topology
    ∃ L : ∀ p, TangentData.TangentSpace S p →ₗ[ℝ] TangentData.TangentSpace T (f p),
      (∀ p, IsDifferential S T f p (L p)) ∧
      BundleDefs.IsMorphismOver R.space.bundle Q.space.bundle f L ∧
      IsSmooth R.space.bundle.totalManifold Q.space.bundle.totalManifold
        (fun z => ⟨f z.proj, L z.proj z.snd⟩)

def scalarType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold m a M} (C : CotangentBundle S) (f : M → ℝ),
    SmoothOnBase S f Set.univ →
    letI := C.realization.space.topology
    letI := C.dual.space.topology
    ∃ df : ∀ p, CotangentFiber S p,
      BundleDefs.IsSmoothSection C.dual.space.bundle df ∧
      ∀ p, ∃ g : TangentData.SmoothGerm S p, g.val = Germ.ofFun f ∧
        ∀ v, df p v = v.val g

def metricType : Prop :=
  Specs.SmoothManifolds.Ch05.BundleMetrics.exists_smoothFiberMetricType.{u,v,w}

def interpolateType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (g h : BundleDefs.FiberMetric B)
    (t : M → ℝ), SmoothOnBase S t Set.univ → (∀ p, t p ∈ Set.Icc (0 : ℝ) 1) →
    ∃ k : BundleDefs.FiberMetric B, ∀ p x y,
      k.form p x y = (1 - t p) * g.form p x y + t p * h.form p x y

end
end JointTopology.TangentContracts
