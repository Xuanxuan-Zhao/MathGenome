import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.GenomeTangent
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Fields
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch08.DistributionTests

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentBundleData
open GeoEleven.GenomeAtlas GeoEleven.GenomeTangent

namespace Specs.GeoEleven.GenomeSections

universe uE uM uP uQ

variable {E : Type uE} {M : Type uM} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {n : ℕ} {S : SmoothManifold n .euclidean M}

local notation "I" => 𝓘(ℝ, E)
local notation "TM" => TangentBundle I M
local notation "TS" => SmoothManifolds.TangentData.TangentSpace
local notation "Field" => Specs.GeoEleven.Fields.SmoothFieldValue I
local notation "FieldOn" => Specs.GeoEleven.Fields.SmoothFieldOnValue I
local notation "LocalField" => SmoothManifolds.DistributionData.IsLocalField

/-- Global fields and ambient fields on open domains have pointwise bijections. -/
def FieldEquivalences (B : TangentBundleStructure S)
    (L : ∀ x : M, TangentSpace I x ≃ₗ[ℝ] TS S x) : Prop :=
  (∃ e : {X : ∀ x : M, TangentSpace I x // Field X} ≃
      SmoothManifolds.VectorFieldData.SmoothField B,
    ∀ X x, (e X).val x = L x (X.val x)) ∧
  ∀ U : Opens M, ∃ e : {X : ∀ x : M, TangentSpace I x // FieldOn X U} ≃
      {Y : SmoothManifolds.VectorFieldData.Section S // LocalField B U Y},
    ∀ X x, (e X).val x = L x (X.val x)

/-- The domain can be any corresponding parameter manifold. A product parameter
domain with base projection gives jointly smooth families of vector fields. -/
def Families (B : TangentBundleStructure S)
    (L : ∀ x : M, TangentSpace I x ≃ₗ[ℝ] TS S x) : Prop :=
  ∀ {P : Type uP} {Q : Type uQ} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [TopologicalSpace Q] [ChartedSpace P Q] [IsManifold 𝓘(ℝ, P) ∞ Q]
    {k : ℕ} {b : P ≃L[ℝ] Euclidean k} {R : SmoothManifold k .euclidean Q},
    Matches b R → ∀ (p : Q → M) (X : ∀ q, TangentSpace I (p q)),
      letI := B.topology
      (ContMDiff 𝓘(ℝ, P) (I).tangent ∞ (fun q => (⟨p q, X q⟩ : TM)) ↔
        IsSmoothMap R B.manifold (fun q => ⟨p q, L (p q) (X q)⟩)) ∧
      ∀ W : Set Q, IsOpen W →
        (ContMDiffOn 𝓘(ℝ, P) (I).tangent ∞ (fun q => (⟨p q, X q⟩ : TM)) W ↔
          ManifoldSmoothOn R.smoothStructure.val B.manifold.smoothStructure.val
            (fun q => ⟨p q, L (p q) (X q)⟩) W)

/-- On a genuine open submanifold the section is defined only at points of
the domain. Restriction along a smaller open submanifold preserves smoothness
and acts by pointwise restriction on either side. -/
def OpenDomains (B : TangentBundleStructure S)
    (L : ∀ x : M, TangentSpace I x ≃ₗ[ℝ] TS S x) (a : E ≃L[ℝ] Euclidean n) : Prop :=
  ∀ (V : Opens M) (R : SmoothManifold n .euclidean V), Matches a R →
    ∀ X : ∀ v : V, TangentSpace I v.val,
      letI := B.topology
      (ContMDiff I (I).tangent ∞ (fun v => (⟨v.val, X v⟩ : TM)) ↔
        IsSmoothMap R B.manifold (fun v => ⟨v.val, L v.val (X v)⟩)) ∧
      (ContMDiff I (I).tangent ∞ (fun v => (⟨v.val, X v⟩ : TM)) →
        ∀ (W : Opens M) (h : W ≤ V) (T : SmoothManifold n .euclidean W),
          Matches a T →
          ContMDiff I (I).tangent ∞ (fun w : W => (⟨w.val, X (Opens.inclusion h w)⟩ : TM)) ∧
          IsSmoothMap T B.manifold
            (fun w : W => ⟨w.val, L w.val (X (Opens.inclusion h w))⟩) ∧
          (∀ w : W, L w.val (X (Opens.inclusion h w)) =
            L (Opens.inclusion h w).val (X (Opens.inclusion h w))))

/-- Pointwise multiplication is closed on smooth local fields and
the transport commutes with it. Taking the whole manifold gives the global case. -/
def ScalarMultiplication (B : TangentBundleStructure S)
    (L : ∀ x : M, TangentSpace I x ≃ₗ[ℝ] TS S x) : Prop :=
  ∀ (U : Opens M) (r : M → ℝ) (X : ∀ x : M, TangentSpace I x),
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ r U → FieldOn X U →
      FieldOn (fun x : M => r x • X x) U ∧
      LocalField B U (fun x => r x • L x (X x)) ∧
      ∀ x, L x (r x • X x) = r x • L x (X x)

/-- In a fixed maximal chart the derivation coordinates are the ordinary
differential coordinates. This equality also applies to families at every
parameter whose base point belongs to the chart source. -/
def FixedCharts (B : TangentBundleStructure S)
    (L : ∀ x : M, TangentSpace I x ≃ₗ[ℝ] TS S x) (a : E ≃L[ℝ] Euclidean n) : Prop :=
  ∀ (c : OpenPartialHomeomorph M E) (_hc : c ∈ IsManifold.maximalAtlas I ∞ M)
    (he : chart a c ∈ S.smoothStructure.val) (x : M) (hx : x ∈ c.source)
    (v : TangentSpace I x),
    B.fiberCoordinates.equiv (chart a c) he x hx (L x v) =
      a (mfderiv I I c x v)

/-- The fixed-chart differential coordinates of a smooth family are
smooth locally at each parameter where that chart is defined. -/
def FamilyCoordinates (a : E ≃L[ℝ] Euclidean n) : Prop :=
  ∀ {P : Type uP} {Q : Type uQ} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [TopologicalSpace Q] [ChartedSpace P Q] [IsManifold 𝓘(ℝ, P) ∞ Q]
    {k : ℕ} {b : P ≃L[ℝ] Euclidean k} {R : SmoothManifold k .euclidean Q},
    Matches b R → ∀ (p : Q → M) (X : ∀ q, TangentSpace I (p q))
      (W : Opens Q), ContMDiffOn 𝓘(ℝ, P) (I).tangent ∞
        (fun q => (⟨p q, X q⟩ : TM)) W →
      ∀ (c : OpenPartialHomeomorph M E), c ∈ IsManifold.maximalAtlas I ∞ M →
        ∀ q ∈ W, p q ∈ c.source →
          ManifoldContDiffToEuclideanAt (⊤ : ℕ∞) R.smoothStructure.val
            (fun y => a (mfderiv I I c (p y) (X y))) q

/-- The section comparison uses the very same intrinsic derivation fibers
and bundle charts as the tangent comparison. -/
def sectionComparisonType : Prop :=
  ∀ {E : Type uE} {M : Type uM} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SecondCountableTopology M] {n : ℕ}
    (a : E ≃L[ℝ] Euclidean n) (S : SmoothManifold n .euclidean M),
    Matches a S → ∃ (B : TangentBundleStructure S)
      (L : ∀ x : M, TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℝ] TS S x),
      (∀ x, Evaluates x (L x)) ∧ FieldEquivalences B L ∧
      Families.{uE, uM, uP, uQ} B L ∧
      OpenDomains B L a ∧ ScalarMultiplication B L ∧ FixedCharts B L a ∧
      FamilyCoordinates.{uE, uM, uP, uQ} (M := M) a

end Specs.GeoEleven.GenomeSections
