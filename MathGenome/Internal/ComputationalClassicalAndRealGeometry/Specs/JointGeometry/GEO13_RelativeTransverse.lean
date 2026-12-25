import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RelativeSmoothing
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Collars
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ParametricTransversality
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.BundleOperations

open Set Topology
open scoped Matrix.Norms.Elementwise ContDiff
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open SmoothManifolds.MapData SmoothManifolds.MapClassData SmoothManifolds.BoundaryData
open SmoothManifolds.TangentData SmoothManifolds.TransversePreimageData
open SmoothManifolds.BundleOperationsData
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.RegularLevelSubmanifolds (atlasBoundary boundaryAtlas)

namespace JointGeometry.RelativeTransverse

open UniversalBundle RelativeSmoothing

/-- The open disk bundle in the finite Thom quotient. -/
abbrev OpenDisk (n N : ℕ) :=
  {y : FiniteThom n (Fin N) // y ≠ basepoint onSphere}

def openZero (n N : ℕ) : Set (OpenDisk n N) :=
  Subtype.val ⁻¹' zeroSection n N

abbrev CoordIndex (N : ℕ) := Unit ⊕ ((Fin N × Fin N) ⊕ Fin N)

noncomputable def flatCoordinates {n N : ℕ} (y : OpenDisk n N) :
    Euclidean (Fintype.card (CoordIndex N)) := fun i =>
  match (Fintype.equivFin (CoordIndex N)).symm i with
  | .inl _ => (coordinates y.val).1
  | .inr (.inl (j, k)) => (coordinates y.val).2.1 j k
  | .inr (.inr j) => (coordinates y.val).2.2 j

/-- A smooth realization of the open bundle and zero section in the
flattened projector and vector coordinates. -/
structure BundleModels (n N : ℕ) where
  ambient : SmoothManifold (Fintype.card (CoordIndex N)) .euclidean
    (Euclidean (Fintype.card (CoordIndex N)))
  ambient_chart : SmoothManifolds.EmbeddedData.euclideanChart _ ∈ ambient.smoothStructure.val
  total : SmoothManifold (n * (N - n) + n) .euclidean (OpenDisk n N)
  zero : SmoothManifold (n * (N - n)) .euclidean (openZero n N)
  total_boundary : intrinsicBoundary total = ∅
  zero_boundary : intrinsicBoundary zero = ∅
  coordinates_embedding : IsSmoothEmbedding total ambient flatCoordinates
  zero_embedding : IsSmoothEmbedding zero total Subtype.val

def bundleModelsType : Prop := ∀ n N, Nonempty (BundleModels n N)

abbrev normalFiber {m k : ℕ} {a b : ModelKind} {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold m a X} {T : SmoothManifold k b Y} {i : X → Y}
    (B : NormalBundle S T i) (p : X) :=
  SmoothManifolds.QuotientData.QuotientFiber (E := fun q => TangentSpace T (i q))
    (fun q => LinearMap.range (B.differential q)) p

/-- The differential identifies the normal bundle of the preimage with
the pullback of the target normal bundle. -/
def HasNormalIdentification {m k l : ℕ} {a b c : ModelKind} {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (S : SmoothManifold m a X) (T : SmoothManifold k b Y) {Z : Set Y}
    (R : SmoothManifold l c Z) (f : X → Y) (hf : IsSmoothMap S T f)
    (P : SmoothManifold (m - (k - l)) a (f ⁻¹' Z)) : Prop :=
  ∃ (A : NormalBundle P S Subtype.val) (B : NormalBundle R T Subtype.val),
    let z : (f ⁻¹' Z) → Z := fun p => ⟨f p.val, p.property⟩
    letI := A.ambientRealization.space.topology
    letI := A.pullback.space.topology
    letI := A.quotient.topology
    letI := B.ambientRealization.space.topology
    letI := B.pullback.space.topology
    letI := B.quotient.topology
    ∃ (e : ∀ p : f ⁻¹' Z, normalFiber A p ≃ₗ[ℝ] normalFiber B (z p)),
      (∀ (p : f ⁻¹' Z) (v : TangentSpace S p.val),
        e p (Submodule.Quotient.mk v) =
          Submodule.Quotient.mk (differentialValue S T f hf p.val v)) ∧
      ∃ (PB : PullbackBundle B.quotient.bundle P z),
        letI := PB.space.topology
        IsSmoothMap A.quotient.bundle.totalManifold PB.space.bundle.totalManifold
          (fun q => ⟨q.proj, e q.proj q.snd⟩) ∧
        IsSmoothMap PB.space.bundle.totalManifold A.quotient.bundle.totalManifold
          (fun q => ⟨q.proj, (e q.proj).symm q.snd⟩)

def CompactPreimage {m k l : ℕ} {a b c : ModelKind} {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (S : SmoothManifold m a X) (T : SmoothManifold k b Y) {Z : Set Y}
    (R : SmoothManifold l c Z) (f : X → Y) (hf : IsSmoothMap S T f) : Prop :=
  IsCompact (f ⁻¹' Z) ∧
    ∃ P : SmoothManifold (m - (k - l)) a (f ⁻¹' Z),
      IsSmoothEmbedding P S Subtype.val ∧
      intrinsicBoundary P = Subtype.val ⁻¹' intrinsicBoundary S ∧
      ((f ⁻¹' Z).Nonempty → (m - (k - l)) + (k - l) = m) ∧
      HasNormalIdentification S T R f hf P

/-- Perturb inside the smooth region containing all the zeros, relative to
the closed fixed set where the full and face tests already hold. -/
def relativeTransverseType : Prop :=
  ∀ (n N m : ℕ) (a : ModelKind) (M : Type) [TopologicalSpace M] [CompactSpace M]
    (S : SmoothManifold m a M) (B : BundleModels n N)
    (f : C(M, FiniteThom n (Fin N))) (V F : Set M)
    (hV : IsOpen V) (_hF : IsClosed F)
    (SV : SmoothManifold m a V),
    SV.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (openSubsetAtlas S.smoothStructure.val V hV) →
    f ⁻¹' zeroSection n N ⊆ V →
    ∀ (hopen : ∀ x ∈ V, f x ≠ basepoint onSphere),
    let fV : V → OpenDisk n N := fun x => ⟨f x.val, hopen x.val x.property⟩
    IsSmoothMap SV B.total fV →
    ∀ (hface : IsContDiffAtlas ⊤ (boundaryAtlas SV.smoothStructure.val)),
    (∀ (x : V) (_hxF : x.val ∈ F) (hx : fV x ∈ openZero n N),
      Specs.Geo06.TransverseInverseImage.TransverseAt SV.smoothStructure.property.1.1
        B.total.smoothStructure.property.1.1 B.zero.smoothStructure.property.1.1 fV x hx) →
    (∀ (x : atlasBoundary SV.smoothStructure.val) (_hxF : x.val.val ∈ F)
        (hx : fV x.val ∈ openZero n N),
      Specs.Geo06.TransverseInverseImage.TransverseAt hface.1
        B.total.smoothStructure.property.1.1 B.zero.smoothStructure.property.1.1
        (fun q => fV q.val) x hx) →
    ∀ ε > (0 : ℝ),
    ∃ (g : C(M, FiniteThom n (Fin N))) (h : f.HomotopyRel g (Vᶜ ∪ F)),
      (∀ t : unitInterval, ∀ x : M,
        dist (coordinates (h (t, x))) (coordinates (f x)) < ε) ∧
      (∀ t : unitInterval, ∀ x : V, h (t, x.val) ≠ basepoint onSphere) ∧
      (∀ t : unitInterval, (fun x => h (t, x)) ⁻¹' zeroSection n N ⊆ V) ∧
      ∃ (gV : V → OpenDisk n N), (∀ x, (gV x).val = g x.val) ∧
        ∃ hg : IsSmoothMap SV B.total gV, CompactPreimage SV B.total B.zero gV hg

end JointGeometry.RelativeTransverse
