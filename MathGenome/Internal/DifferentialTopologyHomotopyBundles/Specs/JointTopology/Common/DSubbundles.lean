import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Tangent
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.MetricSplittings

namespace JointTopology.SubbundleContracts
open SmoothManifolds ModelData AtlasData BundleData BundleOperationsData
  ConstantRankData QuotientData MetricSplittingData BundleMetricData TangentData
noncomputable section
universe u v w z t x y

/-- Adapted frames, the induced bundle on the actual subspaces, and the
smooth quotient on the actual quotient modules. -/
def Construction {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (K : ∀ p, Submodule ℝ (E p)) (k : ℕ) : Prop :=
  IsSmoothSubbundle B k K ∧ SmoothSubbundle B K k ∧
  (∃ V : BundleSpace S k M (fun p => K p), letI := V.topology
    IsSmooth V.bundle.totalManifold B.totalManifold (fun q => ⟨q.proj, q.snd.val⟩)) ∧
  Nonempty (SmoothQuotient.{u,v,w,x,y} B K k)

def constantRankType : Prop :=
  ∀ {n r s : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n a M} {ι : Type v} {κ : Type t}
    {E : M → Type w} {F : M → Type z}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean s) F)]
    (B : SmoothVectorBundle S r ι E) (D : SmoothVectorBundle S s κ F)
    (L : ∀ p, E p →ₗ[ℝ] F p) (k : ℕ), BundleDefs.IsMorphism B D L →
    (∀ p, Module.finrank ℝ (LinearMap.range (L p)) = k) →
    Construction.{u,v,w,x,y} B (fun p => LinearMap.ker (L p)) (r-k) ∧
    Construction.{u,t,z,x,y} D (fun p => LinearMap.range (L p)) k

def orthogonalType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (g : SmoothFiberMetric B)
    (K : ∀ p, Submodule ℝ (E p)) (k : ℕ), SmoothSubbundle B K k →
    ∀ Q : SmoothQuotient.{u,v,w,x,y} B K k, letI := Q.topology
    ∃ H : OrthogonalSplitting B g K k, letI := H.right.topology
    ∃ e : SmoothBundleIso H.right.bundle Q.bundle,
      ∀ p v, e.equiv p v = (K p).mkQ v.val

def immersionType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {P M : Type u}
    [TopologicalSpace P] [TopologicalSpace M]
    (T : Manifold m a P) (S : Manifold n b M) (i : P → M),
    IsSmoothImmersion T S i → Nonempty (NormalBundle T S i)

structure Presentation {m : ℕ} {a : ModelKind} {P : Type u} [TopologicalSpace P]
    (T : Manifold m a P) (r : ℕ) (E : P → Type u)
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)] where
  K : ∀ p, Submodule ℝ (E p)
  space : BundleSpace T r P (QuotientFiber K)

def normalSpace {m n : ℕ} {a b : ModelKind} {P M : Type u}
    [TopologicalSpace P] [TopologicalSpace M]
    {T : Manifold m a P} {S : Manifold n b M} {i : P → M}
    (A : NormalBundle T S i) :
    Presentation T (n-m) (fun p => TangentSpace S (i p)) :=
  letI := A.ambientRealization.space.topology
  letI := A.pullback.space.topology
  letI := A.quotient.topology
  ⟨fun p => LinearMap.range (A.differential p), ⟨A.quotient.topology, A.quotient.bundle⟩⟩

def Comparable {m r : ℕ} {a : ModelKind} {P : Type u} [TopologicalSpace P]
    {T : Manifold m a P} {E : P → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    (X Y : Presentation T r E) : Prop :=
  let K := X.K
  let L := Y.K
  let A := X.space
  let B := Y.space
  letI := A.topology
  letI := B.topology
  ∃ e : @SmoothBundleIso m r r a P _ T P P (QuotientFiber K) (QuotientFiber L)
    _ _ _ _ A.topology B.topology A.bundle B.bundle,
    ∀ p v, e.equiv p ((K p).mkQ v) = (L p).mkQ v

/-- The comparison preserves the class of every ambient vector, including
when the two constructions choose different tangent realizations. -/
def comparisonType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {P M : Type u}
    [TopologicalSpace P] [TopologicalSpace M]
    (T : Manifold m a P) (S : Manifold n b M) (i : P → M),
    IsSmoothEmbedding T S i → ∀ A B : NormalBundle T S i,
    Comparable (normalSpace A) (normalSpace B)

end
end JointTopology.SubbundleContracts
