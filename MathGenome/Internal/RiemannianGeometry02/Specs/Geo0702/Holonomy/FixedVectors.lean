import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LoopSets

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.FixedVectors

open _root_.Geo0702.BundleData
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
open _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
open P202.ConnectionData
open Specs.Geo0702.Holonomy.LoopSets

universe u v w

variable {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

def parallelSections (C : BundleConnection B) : Submodule ℝ (Section B) where
  carrier := {s | IsParallelSection C s}
  zero_mem' := fun X => map_zero (C.cov X)
  add_mem' hs ht := fun X => by rw [map_add, hs X, ht X, add_zero]
  smul_mem' c _ hs := fun X => by rw [map_smul, hs X, smul_zero]

def fixedVectors [ConnectedSpace M] (C : BundleConnection B) (g : SmoothFiberMetric B)
    (hg : IsMetricCompatible C g.form) (p : M) : Submodule ℝ (E p) where
  carrier := {x | ∀ A ∈ fullHolonomyValue C g hg p, (A : E p ≃ₗ[ℝ] E p) x = x}
  zero_mem' := fun A _ => map_zero (A : E p ≃ₗ[ℝ] E p)
  add_mem' hs ht := fun A hA => by rw [map_add, hs A hA, ht A hA]
  smul_mem' c _ hs := fun A hA => by rw [map_smul, hs A hA]

/-- Evaluation at the marked point gives a linear isomorphism onto the
vectors fixed by every full-holonomy transformation. -/
def EvaluationIso : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : BundleConnection B) (g : SmoothFiberMetric B)
    (hg : IsMetricCompatible C g.form) (p : M),
    ∃ L : parallelSections C ≃ₗ[ℝ] fixedVectors C g hg p,
      ∀ s, (L s).val = s.val.val p

end Specs.Geo0702.Holonomy.FixedVectors
