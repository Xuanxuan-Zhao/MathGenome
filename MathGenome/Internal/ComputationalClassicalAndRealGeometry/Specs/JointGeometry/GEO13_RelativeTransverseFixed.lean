import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RelativeTransverseParameter

open Set Topology
open scoped ContDiff
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
open SmoothManifolds.PartitionData
open Specs.Geo06.ParametricTransversality (IsFamilyProduct)
open Specs.Geo06.RegularLevelSubmanifolds (atlasBoundary boundaryAtlas)
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.TransverseInverseImage (TransverseAt)

namespace JointGeometry.RelativeTransverse.FixedSpecs

open UniversalBundle RelativeSmoothing GeometrySpecs

/-- A smooth map to Euclidean space has relatively open lower-rank loci,
including in a source atlas with boundary. -/
def isOpen_differentialRankType : Prop :=
  ∀ {m k r : ℕ} {a : ModelKind} {X : Type} [TopologicalSpace X]
    (S : SmoothManifold m a X)
    (E : SmoothManifold k .euclidean (Euclidean k))
    (_hE : SmoothManifolds.EmbeddedData.euclideanChart k ∈ E.smoothStructure.val)
    (g : X → Euclidean k) (hg : IsSmoothMap S E g),
    IsOpen {x | r ≤ Module.finrank ℝ (differentialValue S E g hg x).range}

/-- A cutoff can be chosen before choosing the product atlas. Its zeros
preserve both transversality tests for the explicit perturbation. -/
def exists_fixedCutoffType : Prop :=
  ∀ {M : Type} [TopologicalSpace M] [CompactSpace M]
    {n N m : ℕ} {a : ModelKind} (S : SmoothManifold m a M) (B : BundleModels n N)
    (f : C(M, FiniteThom n (Fin N))) {V F : Set M}
    (hV : IsOpen V) (_hF : IsClosed F) (SV : SmoothManifold m a V),
    SV.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (openSubsetAtlas S.smoothStructure.val V hV) →
    f ⁻¹' zeroSection n N ⊆ V →
    ∀ (hv : ∀ x ∈ V, f x ≠ basepoint onSphere),
    let fV : V → OpenDisk n N := fun x => ⟨f x.val, hv x.val x.property⟩
    IsSmoothMap SV B.total fV →
    ∀ (hface : IsContDiffAtlas ⊤ (boundaryAtlas SV.smoothStructure.val)),
    (∀ (x : V) (_ : x.val ∈ F) (hx : fV x ∈ openZero n N),
      TransverseAt SV.smoothStructure.property.1.1 B.total.smoothStructure.property.1.1
        B.zero.smoothStructure.property.1.1 fV x hx) →
    (∀ (x : atlasBoundary SV.smoothStructure.val) (_ : x.val.val ∈ F)
        (hx : fV x.val ∈ openZero n N),
      TransverseAt hface.1 B.total.smoothStructure.property.1.1 B.zero.smoothStructure.property.1.1
        (fun w => fV w.val) x hx) →
    ∃ (b : C(M, unitInterval)) (χ : C(M, unitInterval)),
      ScalarSmooth S.smoothStructure.val (fun x => (b x : ℝ)) ∧
      ScalarSmooth S.smoothStructure.val (fun x => (χ x : ℝ)) ∧
      (∀ x, (b x : ℝ) = (χ x : ℝ) * (χ x : ℝ)) ∧
      tsupport (fun x => (b x : ℝ)) ⊆ V \ F ∧
      ∀ {q : ModelKind} (A : SmoothManifold N .euclidean (ParameterDisk N))
        (Q : SmoothManifold (m + N) q (V × ParameterDisk N)),
        IsFamilyProduct SV A Q →
        ∀ (hQb : IsContDiffAtlas ⊤ (boundaryAtlas Q.smoothStructure.val)),
        let G := fun z : V × ParameterDisk N =>
          perturbOpenDisk (fV z.1) (intervalProduct 1 (b z.1.val)) z.2
        IsSmoothMap Q B.total G →
        (∀ z (hz : G z ∈ openZero n N), (b z.1.val : ℝ) = 0 →
          TransverseAt Q.smoothStructure.property.1.1 B.total.smoothStructure.property.1.1
            B.zero.smoothStructure.property.1.1 G z hz) ∧
        (∀ (z : atlasBoundary Q.smoothStructure.val) (hz : G z.val ∈ openZero n N),
          (b z.val.1.val : ℝ) = 0 →
          TransverseAt hQb.1 B.total.smoothStructure.property.1.1
            B.zero.smoothStructure.property.1.1 (fun w => G w.val) z hz)

end JointGeometry.RelativeTransverse.FixedSpecs
