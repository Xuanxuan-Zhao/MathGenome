import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DSmoothBundle
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.VBundle

noncomputable section
namespace JointTopology.Comparison
open SmoothManifolds ModelData BundleData BundleOperationsData Bundle
open scoped Bundle TensorProduct
universe u v w z t l
variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {ι : Type v} {E : M → Type w}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  (B : SmoothVectorBundle S r ι E)

/-- An identification over the identity with prescribed fiber maps. -/
def Identifies (_B : SmoothVectorBundle S r ι E) (V : VBundle ℝ M)
    (e : ∀ x, E x ≃ₗ[ℝ] V.E x) : Prop :=
  ∃ h : TotalSpace (Euclidean r) E ≃ₜ V.Total,
    ∀ x v, h ⟨x,v⟩ = ⟨x,e x v⟩

structure Presentation where
  V : VBundle ℝ M
  e : ∀ x, E x ≃ₗ[ℝ] V.E x
  model : V.F ≃ₗ[ℝ] Euclidean r
  chart : ι → Trivialization V.F (π V.F V.E)
  atlas : ∀ i, MemTrivializationAtlas (chart i)
  domain : ∀ i, (chart i).baseSet = B.baseSet i
  coords : ∀ i x, x ∈ B.baseSet i → ∀ v, model (chart i ⟨x,e x v⟩).2 =
    (B.trivialization i ⟨x,v⟩).2
  total : Identifies B V e

def dualMap (P : Presentation B) (x : M) :
    Module.Dual ℝ (E x) ≃ₗ[ℝ] P.V.dual.E x :=
  ((P.e x).arrowCongr (LinearEquiv.refl ℝ ℝ)).trans (LinearMap.toContinuousLinearMap : (P.V.E x →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (P.V.E x →L[ℝ] ℝ))

namespace Spec

def present : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {ι : Type v} {E : M → Type w}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  (B : SmoothVectorBundle S r ι E) (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : H ≃ₗ[ℝ] Euclidean r),
    ∃ P : Presentation B, ∃ h : P.V.F = H,
      ∀ v, P.model v = A (cast h v)

def metric : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {ι : Type v} {E : M → Type w}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  (B : SmoothVectorBundle S r ι E) (P : Presentation B) (g : BundleMetricData.SmoothFiberMetric B),
    ∃ m : P.V.Metric, ∀ x u v, m.inner x (P.e x u) (P.e x v) = g.form x u v

def pull : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {ι : Type v} {E : M → Type w}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  (B : SmoothVectorBundle S r ι E) (P : Presentation B) {m : ℕ} {b : ModelKind} {N : Type l} [TopologicalSpace N]
    (T : Manifold m b N) (f : N → M) (hf : IsSmooth T S f) (R : PullbackBundle B T f),
    letI := R.space.topology
    Identifies R.space.bundle (P.V.pullback ⟨f, continuous_iff_continuousAt.mpr fun x => (hf x).1⟩)
      (fun y => P.e (f y))

def dual : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {ι : Type v} {E : M → Type w}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  (B : SmoothVectorBundle S r ι E) (P : Presentation B) (R : DualBundle B),
    letI := R.space.topology
    Identifies R.space.bundle P.V.dual (dualMap B P)

def iso : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {ι : Type v} {E : M → Type w}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  (B : SmoothVectorBundle S r ι E) {s : ℕ} {κ : Type t} {G : M → Type z}
  [∀ x, AddCommGroup (G x)] [∀ x, Module ℝ (G x)]
  [TopologicalSpace (TotalSpace (Euclidean s) G)]
  (D : SmoothVectorBundle S s κ G) (P : Presentation B) (Q : Presentation D) (L : BundleDefs.Isomorphism B D),
    ∃ I : P.V.Iso Q.V, ∀ x v, I.equiv x (P.e x v) = Q.e x (L.val x v)

def sum : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {ι : Type v} {E : M → Type w}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  (B : SmoothVectorBundle S r ι E) {s : ℕ} {κ : Type t} {G : M → Type z}
  [∀ x, AddCommGroup (G x)] [∀ x, Module ℝ (G x)]
  [TopologicalSpace (TotalSpace (Euclidean s) G)]
  (D : SmoothVectorBundle S s κ G) (P : Presentation B) (Q : Presentation D) (R : DirectSumBundle B D),
    letI := R.space.topology
    Identifies R.space.bundle (P.V.sum Q.V) (fun x => (P.e x).prodCongr (Q.e x))

def tensor : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {ι : Type v} {E : M → Type w}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  (B : SmoothVectorBundle S r ι E) {s : ℕ} {κ : Type t} {G : M → Type z}
  [∀ x, AddCommGroup (G x)] [∀ x, Module ℝ (G x)]
  [TopologicalSpace (TotalSpace (Euclidean s) G)]
  (D : SmoothVectorBundle S s κ G) (P : Presentation B) (Q : Presentation D) (R : TensorBundle B D),
    letI := R.space.topology
    Identifies R.space.bundle (P.V.tensor Q.V) (fun x =>
      (TensorProduct.congr (P.e x) (Q.e x)).trans (P.V.tensorEquiv Q.V x))

end Spec
end JointTopology.Comparison
