import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoMetricData

/-! Smooth metric duality on the canonical tangent and cotangent bundles. -/

namespace Geo0701.PseudoDuality.Specs

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
open SmoothManifolds.TangentData SmoothManifolds.BundleData SmoothManifolds.SectionExtensionData
open P202.ConnectionData
open Geo0701.PseudoMetricData.Specs (PseudoMetric sharp)

universe u

/-- Lowering an index is smooth on the actual tangent total space. -/
def flat_smoothType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S),
    IsSmoothMap (tangentBundle S).totalManifold (cotangentBundle S).totalManifold
      (fun q => ⟨q.proj, g.form q.proj q.snd⟩)

/-- Raising an index is smooth on the actual cotangent total space. -/
def sharp_smoothType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S),
    IsSmoothMap (cotangentBundle S).totalManifold (tangentBundle S).totalManifold
      (fun q => ⟨q.proj, sharp g q.proj q.snd⟩)

/-- Lowering a smooth tangent field gives a smooth covector section. -/
def flat_section_smoothType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (X : Field S),
    SmoothSection (cotangentBundle S) (fun p => g.form p (X.val p))

/-- Raising a smooth covector section gives a smooth tangent field. -/
def sharp_section_smoothType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (ω : Section (cotangentBundle S)),
    SmoothSection (tangentBundle S) (fun p => sharp g p (ω.val p))

/-- The pairing of two smooth tangent fields is globally smooth. -/
def pairing_smoothType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (X Y : Field S),
    (fun p => g.form p (X.val p) (Y.val p)) ∈ globalSmoothAlgebra S

end Geo0701.PseudoDuality.Specs
