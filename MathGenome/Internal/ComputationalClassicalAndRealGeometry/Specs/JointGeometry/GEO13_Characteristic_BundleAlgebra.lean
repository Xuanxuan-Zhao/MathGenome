import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Characteristic
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.Tensors

/-! Auxiliary naturality and stabilization interfaces for monomial characteristic classes. -/

namespace JointGeometry.Characteristic.BundleAlgebraSpecs

noncomputable section

open Bundle
open scoped Bundle JointGeometry.Characteristic.Specs
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData (Euclidean)
open SmoothManifolds.TensorData (IsLocalDiffeomorphism)
open JointGeometry.Smooth (Manifold)
open JointGeometry.Characteristic.Specs (bundleClass tangentClass)
open JointGeometry.Flags.Specs (cupRing)
open _root_.Specs.Geo0702.Spin.Projectivization (MetricBundle)

universe u v w

def bundleClass_pullback_of_linear_type : Prop :=
  ∀ {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {m : ℕ}
    {I : Type v} {J : Type w} {E : X → Type u} {F : Y → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ y, AddCommGroup (F y)] [∀ y, Module ℝ (F y)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) F)]
    (A : MetricBundle m I E) (B : MetricBundle m J F) (f : C(X, Y))
    (g : ∀ x, E x ≃ₗ[ℝ] F (f x))
    (hg : Continuous (fun p : TotalSpace (Euclidean (m + 1)) E =>
      (⟨f p.proj, g p.proj p.2⟩ : TotalSpace (Euclidean (m + 1)) F)))
    {d : ℕ} (lam : Nat.Partition d),
    bundleClass A lam = cupRing.pullback (TopCat.ofHom f) (bundleClass B lam)

def bundleClass_stabilization_type : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y]
    {m n : ℕ} {E F : Y → Type u}
    [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
    [∀ y, AddCommGroup (F y)] [∀ y, Module ℝ (F y)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    [TopologicalSpace (TotalSpace (Euclidean (n + 1)) F)]
    [TopologicalSpace (TotalSpace (Euclidean ((m + n + 1) + 1)) (fun y => E y × F y))]
    {I J K : Type v}
    (B : MetricBundle m I E) (C : MetricBundle n J F)
    (D : MetricBundle (m + n + 1) K (fun y => E y × F y))
    (hs : JointGeometry.WhitneySum.Specs.IsSumTopology
      (X := Y) (m := m) (n := n) (E := E) (F := F))
    (ht : JointGeometry.WhitneySum.Specs.IsTrivial (E := F) n) {d : ℕ} (lam : Nat.Partition d),
    bundleClass D lam = bundleClass B lam

def bundleClass_metric_independent_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X]
    {I : Type v} {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    (A B : MetricBundle m I E) {d : ℕ} (lam : Nat.Partition d),
    bundleClass A lam = bundleClass B lam

def tangentClass_localDiffeomorphism_type : Prop :=
  ∀ {d : ℕ} {a b : ModelKind} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (S : Manifold d a X) (T : Manifold d b Y)
    (f : X → Y) (hf : IsLocalDiffeomorphism S T f) (lam : Nat.Partition d),
    tangentClass S lam =
      cupRing.pullback (TopCat.ofHom
        (⟨f, continuous_iff_continuousAt.mpr (fun x => (hf.1 x).1)⟩ : C(X, Y))) (tangentClass T lam)

end

end JointGeometry.Characteristic.BundleAlgebraSpecs
