import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ImmersionNormalBundle
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.MetricSplittings

/-! The common tubular parametrization data for C06.07, D02.05 and D02.07. -/

set_option autoImplicit false

namespace Specs.Geo06.TubularParametrizations

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.DifferentialData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.QuotientData
  _root_.SmoothManifolds.MetricSplittingData
open Bundle Set
open Specs.Geo06.ManifoldMapClasses (IsSmoothEmbeddingValue)

universe u v

section Inclusion

variable {m n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
  {s : Set M} {S : SmoothManifold m a s} {A : SmoothManifold n b M}

abbrev NormalFiber (N : NormalBundle S A Subtype.val) (p : s) :=
  QuotientFiber (E := fun x : s => TangentSpace A x.val)
    (fun x => LinearMap.range (N.differential x)) p

abbrev NormalTotal (N : NormalBundle S A Subtype.val) :=
  TotalSpace (Euclidean (n - m)) (NormalFiber N)

abbrev normalTopology (N : NormalBundle S A Subtype.val) : TopologicalSpace (NormalTotal N) := by
  letI := N.ambientRealization.space.topology
  letI := N.pullback.space.topology
  exact N.quotient.topology

abbrev normalBundle (N : NormalBundle S A Subtype.val) :
    @SmoothVectorBundle m a s _ S (n - m) s (NormalFiber N)
      (fun _ => inferInstance) (fun _ => inferInstance) (normalTopology N) := by
  letI := N.ambientRealization.space.topology
  letI := N.pullback.space.topology
  exact N.quotient.bundle

/-- The canonical projection to the actual normal quotient. -/
abbrev normalProjection (N : NormalBundle S A Subtype.val) (p : s) :=
  @quotientProjection s (fun x => TangentSpace A x.val)
    (fun _ => inferInstance) (fun _ => inferInstance)
    (fun x => LinearMap.range (N.differential x)) p

def normalBundle_existsType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M] {s : Set M}
    (S : SmoothManifold m a s) (A : SmoothManifold n b M),
    IsSmoothEmbeddingValue S A Subtype.val → Nonempty (NormalBundle S A Subtype.val)

end Inclusion

section Vertical

variable {m r : ℕ} {a : ModelKind} {P : Type u} [TopologicalSpace P]
  {S : SmoothManifold m a P} {ι : Type v} {E : P → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]

/-- The two-sided curve in the fiber through its zero vector. -/
def fiberRay (p : P) (v : E p) (t : ℝ) : TotalSpace (Euclidean r) E :=
  ⟨p, t • v⟩

/-- The vertical tangent at zero is specified by its derivation on smooth germs.
It is the velocity at zero of the actual fiber-scaling curve. -/
def IsVerticalTangent (B : SmoothVectorBundle S r ι E) (p : P) (v : E p)
    (w : TangentSpace B.totalManifold (⟨p, 0⟩ : TotalSpace (Euclidean r) E)) : Prop :=
  CurveRepresentsDerivation B.totalManifold ⟨p, 0⟩ .twoSided (fiberRay p v) w

def verticalTangent_existsUniqueType : Prop :=
  ∀ {m r : ℕ} {a : ModelKind} {P : Type u} [TopologicalSpace P]
    {S : SmoothManifold m a P} {ι : Type v} {E : P → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (p : P) (v : E p), ∃! w, IsVerticalTangent B p v w

end Vertical

section Tubes

variable {m n r : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
  {s : Set M} {S : SmoothManifold m a s} {A : SmoothManifold n b M}
  {ι : Type v} {E : s → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]

/-- A diffeomorphism of open subsets, tested in the two ambient atlases.
The inverse is defined on the open target. Forward values outside the
source play no role in the smoothness tests or in the derivative along zero. -/
structure Tube (B : SmoothVectorBundle S r ι E) (A : SmoothManifold n b M) where
  source : Set (TotalSpace (Euclidean r) E)
  target : Set M
  open_source : IsOpen source
  open_target : IsOpen target
  map : TotalSpace (Euclidean r) E → M
  bijOn : BijOn map source target
  smooth : ManifoldSmoothOn B.totalManifold.smoothStructure.val
    A.smoothStructure.val map source
  inverse_smooth : ManifoldSmooth (openSubsetAtlas A.smoothStructure.val target open_target)
    B.totalManifold.smoothStructure.val (fun y => ((bijOn.equiv map).symm y).val)
  zero_mem : ∀ p : s, (⟨p, 0⟩ : TotalSpace (Euclidean r) E) ∈ source
  zero_eq : ∀ p : s, map ⟨p, 0⟩ = p.val

/-- The ambient tangent obtained by differentiating the image of the fiber
curve. This expresses the differential on the vertical tangent using the
open-domain identifications, without choosing a separate tangent model. -/
def Tube.IsVerticalImage {B : SmoothVectorBundle S r ι E} (θ : Tube B A)
    (p : s) (v : E p) (w : TangentSpace A p.val) : Prop :=
  CurveRepresentsDerivation A p.val .twoSided (θ.map ∘ fiberRay p v) w

def verticalImage_existsUniqueType : Prop :=
  ∀ {m n r : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    {s : Set M} {S : SmoothManifold m a s} {A : SmoothManifold n b M}
    {ι : Type v} {E : s → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (θ : Tube B A) (p : s) (v : E p),
    ∃! w, θ.IsVerticalImage p v w

/-- The curve expression agrees with applying the intrinsic differential of
the open map germ to the vertical tangent. -/
def verticalImage_differentialType : Prop :=
  ∀ {m n r : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    {s : Set M} {S : SmoothManifold m a s} {A : SmoothManifold n b M}
    {ι : Type v} {E : s → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (θ : Tube B A) (p : s) (v : E p),
    ∃! L : TangentSpace B.totalManifold ⟨p, 0⟩ →ₗ[ℝ]
        TangentSpace A (θ.map ⟨p, 0⟩),
      IsDifferential B.totalManifold A θ.map ⟨p, 0⟩ L ∧
        ∀ w, IsVerticalTangent B p v w →
          θ.IsVerticalImage p v (θ.zero_eq p ▸ L w)

structure NormalizedTube (N : NormalBundle S A Subtype.val) where
  tube : letI := normalTopology N; Tube (normalBundle N) A
  normalized : letI := normalTopology N; ∀ (p : s) (v : NormalFiber N p),
    ∃ w, tube.IsVerticalImage p v w ∧ normalProjection N p w = v

structure UnnormalizedTube (B : SmoothVectorBundle S r ι E)
    (N : NormalBundle S A Subtype.val) where
  tube : Tube B A
  normalIso : letI := normalTopology N; SmoothBundleIso B (normalBundle N)
  vertical_eq : letI := normalTopology N; ∀ (p : s) (v : E p),
    ∃ w, tube.IsVerticalImage p v w ∧ normalProjection N p w = normalIso.equiv p v

/-- Normalization is precomposition by the inverse total-space bundle
isomorphism. The domain is its preimage of the old domain, equivalently the
forward image under the bundle isomorphism. -/
def normalize_existsType : Prop :=
  ∀ {m n r : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    {s : Set M} {S : SmoothManifold m a s} {A : SmoothManifold n b M}
    {ι : Type v} {E : s → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} {N : NormalBundle S A Subtype.val}
    (θ : UnnormalizedTube B N),
    letI := normalTopology N
    ∃ τ : NormalizedTube N,
      τ.tube.source = (fun z : NormalTotal N =>
        (⟨z.proj, (θ.normalIso.equiv z.proj).symm z.snd⟩ :
          TotalSpace (Euclidean r) E)) ⁻¹' θ.tube.source ∧
      τ.tube.target = θ.tube.target ∧
      ∀ z ∈ τ.tube.source,
        τ.tube.map z = θ.tube.map ⟨z.proj, (θ.normalIso.equiv z.proj).symm z.snd⟩

end Tubes

abbrev NormalFiberType := type_of% @NormalFiber
abbrev NormalTotalType := type_of% @NormalTotal
abbrev normalTopologyType := type_of% @normalTopology
abbrev normalBundleType := type_of% @normalBundle
abbrev normalProjectionType := type_of% @normalProjection
abbrev fiberRayType := type_of% @fiberRay
abbrev IsVerticalTangentType.{x,y} := type_of% @IsVerticalTangent.{x,y}
abbrev TubeType.{x,y} := type_of% @Tube.{x,y}
abbrev Tube.IsVerticalImageType.{x,y} := type_of% @Tube.IsVerticalImage.{x,y}
abbrev NormalizedTubeType := type_of% @NormalizedTube
abbrev UnnormalizedTubeType.{x,y} := type_of% @UnnormalizedTube.{x,y}

abbrev TubeValue : TubeType.{u,v} := @Tube.{u,v}
abbrev NormalizedTubeValue : NormalizedTubeType.{u} := @NormalizedTube.{u}
abbrev UnnormalizedTubeValue : UnnormalizedTubeType.{u,v} := @UnnormalizedTube.{u,v}

end Specs.Geo06.TubularParametrizations
