import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RelativeTransverseGeometry

open Set
open scoped ContDiff
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
open SmoothManifolds.TangentData SmoothManifolds.FrameData
open Specs.Geo06.ParametricTransversality
open Specs.Geo06.RegularLevelSubmanifolds (atlasBoundary boundaryAtlas)
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.TransverseInverseImage (TransverseAt)

namespace JointGeometry.RelativeTransverse.ParameterSpecs

open UniversalBundle RelativeSmoothing GeometrySpecs

def scaledVector {n N : ℕ} (y : OpenDisk n N) : Euclidean N :=
  (coordinates y.val).2.2

def scaledVectorType := ∀ {n N : ℕ}, OpenDisk n N → Euclidean N

def exists_parameterChartType : Prop :=
  ∀ N, ∃ (E : SmoothManifold N .euclidean (Euclidean N))
    (A : SmoothManifold N .euclidean (ParameterDisk N))
    (c : ModelChart N .euclidean (ParameterDisk N)),
    SmoothManifolds.EmbeddedData.euclideanChart N ∈ E.smoothStructure.val ∧
    IsSmoothMap A E Subtype.val ∧ c ∈ A.smoothStructure.val ∧
    ∀ p : ParameterDisk N, p ∈ c.source ∧ (c p).val = p.val

def smooth_scaledVectorType : Prop :=
  ∀ {n N : ℕ} (B : BundleModels n N) (E : SmoothManifold N .euclidean (Euclidean N)),
    SmoothManifolds.EmbeddedData.euclideanChart N ∈ E.smoothStructure.val →
    IsSmoothMap B.total E scaledVector

def scaledVector_zeroType : Prop :=
  ∀ {n N : ℕ} (z : openZero n N), scaledVector z.val = 0

def differential_scaledVector_annihilatesType : Prop :=
  ∀ {n N : ℕ} (B : BundleModels n N) (E : SmoothManifold N .euclidean (Euclidean N))
    (h : IsSmoothMap B.total E scaledVector) (z : openZero n N),
    LinearMap.range (differentialValue B.zero B.total Subtype.val B.zero_embedding.1 z) ≤
      LinearMap.ker (differentialValue B.total E scaledVector h z.val)

def differential_rank_of_parameterType : Prop :=
  ∀ {n N m : ℕ} {a : ModelKind} {X : Type} [TopologicalSpace X]
    (B : BundleModels n N) (E : SmoothManifold N .euclidean (Euclidean N))
    (A : SmoothManifold N .euclidean (ParameterDisk N))
    (c : ModelChart N .euclidean (ParameterDisk N))
    (hE : SmoothManifolds.EmbeddedData.euclideanChart N ∈ E.smoothStructure.val)
    (hc : c ∈ A.smoothStructure.val)
    (hcoord : ∀ p : ParameterDisk N, p ∈ c.source ∧ (c p).val = p.val)
    (S : SmoothManifold m a X) (f : X → OpenDisk n N) (hf : IsSmoothMap S B.total f)
    (s : ParameterDisk N → X) (hs : IsSmoothMap A S s)
    (y : OpenDisk n N) (t : unitInterval) (ht : 0 < (t : ℝ)) (v : ParameterDisk N)
    (heq : ∀ p, f (s p) = perturbOpenDisk y t p)
    (hz : f (s v) ∈ openZero n N) (h : IsSmoothMap B.total E scaledVector),
    n ≤ Module.finrank ℝ ((differentialValue B.total E scaledVector h (f (s v))).comp
      (differentialValue S B.total f hf (s v))).range

def transverse_of_scaledVector_rankType : Prop :=
  ∀ {n N m : ℕ} {a : ModelKind} {X : Type} [TopologicalSpace X]
    (B : BundleModels n N) (E : SmoothManifold N .euclidean (Euclidean N))
    (S : SmoothManifold m a X) (f : X → OpenDisk n N) (hf : IsSmoothMap S B.total f)
    (x : X) (hz : f x ∈ openZero n N) (h : IsSmoothMap B.total E scaledVector),
    n ≤ Module.finrank ℝ ((differentialValue B.total E scaledVector h (f x)).comp
      (differentialValue S B.total f hf x)).range →
    TransverseAt S.smoothStructure.property.1.1 B.total.smoothStructure.property.1.1
      B.zero.smoothStructure.property.1.1 f x hz

def positive_product_family_transverseType : Prop :=
  ∀ {n N m : ℕ} {a q : ModelKind} {X : Type} [TopologicalSpace X]
    (B : BundleModels n N) (E : SmoothManifold N .euclidean (Euclidean N))
    (A : SmoothManifold N .euclidean (ParameterDisk N))
    (c : ModelChart N .euclidean (ParameterDisk N))
    (hE : SmoothManifolds.EmbeddedData.euclideanChart N ∈ E.smoothStructure.val)
    (hc : c ∈ A.smoothStructure.val)
    (hcoord : ∀ p : ParameterDisk N, p ∈ c.source ∧ (c p).val = p.val)
    (S : SmoothManifold m a X) (Q : SmoothManifold (m + N) q (X × ParameterDisk N))
    (hQ : IsFamilyProduct S A Q)
    (hQb : IsContDiffAtlas ⊤ (boundaryAtlas Q.smoothStructure.val))
    (f : X → OpenDisk n N) (χ : X → unitInterval),
    let F := fun z : X × ParameterDisk N => perturbOpenDisk (f z.1)
      (intervalProduct 1 (χ z.1)) z.2
    IsSmoothMap Q B.total F →
    (∀ z (hz : F z ∈ openZero n N), 0 < (χ z.1 : ℝ) →
      TransverseAt Q.smoothStructure.property.1.1 B.total.smoothStructure.property.1.1
        B.zero.smoothStructure.property.1.1 F z hz) ∧
    (∀ (z : atlasBoundary Q.smoothStructure.val) (hz : F z.val ∈ openZero n N),
      0 < (χ z.val.1 : ℝ) →
      TransverseAt hQb.1 B.total.smoothStructure.property.1.1
        B.zero.smoothStructure.property.1.1 (fun w => F w.val) z hz)

def scaledVector_rank_at_zeroType : Prop :=
  ∀ {n N : ℕ} (B : BundleModels n N) (E : SmoothManifold N .euclidean (Euclidean N))
    (_hE : SmoothManifolds.EmbeddedData.euclideanChart N ∈ E.smoothStructure.val)
    (h : IsSmoothMap B.total E scaledVector) (z : openZero n N),
    Module.finrank ℝ (differentialValue B.total E scaledVector h z.val).range = n

end JointGeometry.RelativeTransverse.ParameterSpecs
