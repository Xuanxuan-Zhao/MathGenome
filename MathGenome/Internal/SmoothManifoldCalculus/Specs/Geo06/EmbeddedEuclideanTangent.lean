import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentBundleRealization
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentFunctor
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ConstantRankBundleMorphisms
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Tangent.EmbeddedComparison

/-! Independent contracts for the embedded tangent bundle and comparison in C02.04. -/

namespace Specs.Geo06.EmbeddedEuclideanTangent

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.TangentBundleData
  _root_.SmoothManifolds.DifferentialData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.ConstantRankData
open Specs.Geo06.TangentDifferential (differentialValue)
open Set Filter Bundle
open scoped Topology

abbrev embedded_tangent_comparisonType :=
  Specs.SmoothManifolds.Tangent.EmbeddedComparison.embedded_tangent_comparisonType
abbrev embedded_image_independentType :=
  Specs.SmoothManifolds.Tangent.EmbeddedComparison.embedded_image_independentType
abbrev embedded_boundary_tangentType :=
  Specs.SmoothManifolds.Tangent.EmbeddedComparison.embedded_boundary_tangentType

/-- The product bundle in its global identity trivialization. -/
structure EuclideanProductBundle {n : ℕ} {a : ModelKind} {M : Type}
    [TopologicalSpace M] (S : SmoothManifold n a M) (N : ℕ) where
  space : BundleSpace S N Unit (fun _ => Euclidean N)
  domain : letI := space.topology; space.bundle.baseSet () = univ
  coordinates : letI := space.topology; ∀ (p : M) (w : Euclidean N),
    (space.bundle.trivialization () ⟨p, w⟩).2 = w

/-- The actual image fibers, with coordinates induced from the given canonical
tangent realization. The ambient morphism is the full inclusion differential. -/
structure ImageBundle {n N : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
    {S : SmoothManifold n a M} {TB : TangentBundleStructure S}
    (R : TangentRealization TB) (T : SmoothManifold N .euclidean (Euclidean N))
    (j : M → Euclidean N) (D : EuclideanProductBundle S N) where
  smooth : IsSmoothMap S T j
  ambientCoords : ∀ p, TangentSpace T (j p) ≃ₗ[ℝ] Euclidean N
  isAmbientCoords : ∀ p, IsChartCoordinates T (j p) (_root_.SmoothManifolds.EmbeddedData.euclideanChart N)
    (ambientCoords p)
  linearMap : ∀ p, TangentSpace S p →ₗ[ℝ] Euclidean N
  isDifferential : ∀ p, linearMap p =
    (ambientCoords p).toLinearMap.comp (differentialValue S T j smooth p)
  smooth_morphism : letI := R.space.topology; letI := D.space.topology
    IsSmoothMap R.space.bundle.totalManifold D.space.bundle.totalManifold
      (fun q => ⟨q.proj, linearMap q.proj q.snd⟩)
  rank : ∀ p, Module.finrank ℝ (LinearMap.range (linearMap p)) = n
  adapted : letI := D.space.topology
    IsSmoothSubbundle D.space.bundle n (fun p => LinearMap.range (linearMap p))
  space : BundleSpace S n (TangentIndex S) (fun p => LinearMap.range (linearMap p))
  equiv : ∀ p, TangentSpace S p ≃ₗ[ℝ] LinearMap.range (linearMap p)
  equiv_apply : ∀ p v, (equiv p v).val = linearMap p v
  domain : letI := R.space.topology; letI := space.topology
    ∀ i, space.bundle.baseSet i = R.space.bundle.baseSet i
  coordinates : letI := R.space.topology; letI := space.topology
    PreservesTrivializations R.space.bundle space.bundle equiv
  smooth_forward : letI := R.space.topology; letI := space.topology
    IsSmoothMap R.space.bundle.totalManifold space.bundle.totalManifold
      (fun q => ⟨q.proj, equiv q.proj q.snd⟩)
  smooth_inverse : letI := R.space.topology; letI := space.topology
    IsSmoothMap space.bundle.totalManifold R.space.bundle.totalManifold
      (fun q => ⟨q.proj, (equiv q.proj).symm q.snd⟩)
  smooth_inclusion : letI := space.topology; letI := D.space.topology
    IsSmoothMap space.bundle.totalManifold D.space.bundle.totalManifold
      (fun q => ⟨q.proj, q.snd.val⟩)
  inclusion_embedding : letI := space.topology; letI := D.space.topology
    Topology.IsEmbedding (fun q : Bundle.TotalSpace (Euclidean n)
        (fun p => LinearMap.range (linearMap p)) =>
      (⟨q.proj, q.snd.val⟩ : Bundle.TotalSpace (Euclidean N) (fun _ : M => Euclidean N)))
  parametrization_formula :
    ∀ (i : TangentIndex S) (p : M) (hp : p ∈ i.val.source)
      (V : Set (Euclidean n)) (H : Euclidean n → Euclidean N),
      _root_.SmoothManifolds.EmbeddedData.IsParametrizationAt j i.val p V H → ∀ v : TangentSpace S p,
      linearMap p v =
        fderiv ℝ H (i.val p).val (TB.fiberCoordinates.equiv i.val i.property p hp v)

def exists_euclideanProductBundleType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
    (S : SmoothManifold n a M) (N : ℕ), Nonempty (EuclideanProductBundle S N)

def exists_imageBundleType : Prop :=
  ∀ {n N : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
    (S : SmoothManifold n a M) (j : M → Euclidean N),
    _root_.SmoothManifolds.EmbeddedData.HasFullRankParametrizations S j →
    ∀ (T : SmoothManifold N .euclidean (Euclidean N)),
    _root_.SmoothManifolds.EmbeddedData.euclideanChart N ∈ T.smoothStructure.val →
    ∀ (TB : TangentBundleStructure S) (R : TangentRealization TB)
      (D : EuclideanProductBundle S N), Nonempty (ImageBundle R T j D)

/-- On the actual image bundles the conjugated tangent map is smooth. In the
image coordinates induced from the two parametrizations its fiber map is the
Jacobian of every local ambient representative, also at face points. -/
def transported_differentialType : Prop :=
  ∀ {n m N P : ℕ} {a b : ModelKind} {M Q : Type}
    [TopologicalSpace M] [TopologicalSpace Q]
    {S : SmoothManifold n a M} {U : SmoothManifold m b Q}
    {TB : TangentBundleStructure S} {TC : TangentBundleStructure U}
    {R : TangentRealization TB} {C : TangentRealization TC}
    {T : SmoothManifold N .euclidean (Euclidean N)}
    {W : SmoothManifold P .euclidean (Euclidean P)}
    {j : M → Euclidean N} {k : Q → Euclidean P}
    {D : EuclideanProductBundle S N} {E : EuclideanProductBundle U P}
    (I : ImageBundle R T j D) (J : ImageBundle C W k E)
    (f : M → Q) (hf : IsSmoothMap S U f),
    letI := I.space.topology; letI := J.space.topology
    let L := fun p w => J.equiv (f p) (differentialValue S U f hf p ((I.equiv p).symm w))
    IsSmoothMap I.space.bundle.totalManifold J.space.bundle.totalManifold
        (fun q => ⟨f q.proj, L q.proj q.snd⟩) ∧
    ∀ (p : M) (i : TangentIndex S) (d : TangentIndex U)
      (_hp : p ∈ i.val.source) (_hfp : f p ∈ d.val.source)
      (V : Set (Euclidean n)) (H : Euclidean n → Euclidean m),
      IsOpen V → (i.val p).val ∈ V → ContDiffOn ℝ (⊤ : ℕ∞) H V →
      (fun q => H (i.val q).val) =ᶠ[𝓝 p] (fun q => (d.val (f q)).val) →
      ∀ w : LinearMap.range (I.linearMap p),
        (J.space.bundle.trivialization d ⟨f p, L p w⟩).2 =
          fderiv ℝ H (i.val p).val ((I.space.bundle.trivialization i ⟨p, w⟩).2)

end Specs.Geo06.EmbeddedEuclideanTangent
