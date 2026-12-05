import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiniteRegularityTangentBundle
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentBundleStructure
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentDifferential

/-! Finite-regularity differentials and their total maps in GEO-06 C02.03. -/
namespace Specs.Geo06.FiniteRegularityTangent

open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.FiniteRegularityData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.DifferentialData
open _root_.SmoothManifolds.TangentBundleData (TangentBundleStructure)
open Specs.Geo06.FiniteRegularityTangentBundle (Bundle TotalSpace projection)
open Set Filter
open scoped Topology

set_option linter.checkUnivs false

universe u v w

abbrev tangentClass_eq_iffType :=
  Specs.SmoothManifolds.Tangent.FiniteRegularity.tangentClass_eq_iffType.{u}

abbrev fiberModel_existsType :=
  Specs.SmoothManifolds.Tangent.FiniteRegularity.fiberModel_existsType.{u}

section Maps
variable {n m l : ℕ} {a b c : _root_.SmoothManifolds.ModelKind}
  {M : Type u} {N : Type v} {P : Type w}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)} {C : Set (ModelChart l c P)}

/-- Conjugate the actual ambient Jacobian by the fiber coordinates in one
pair of covering charts. The pointwise theorem makes the choice irrelevant. -/
noncomputable def coordinateDifferential (hA : IsAtlas A) (hB : IsAtlas B)
    (f : M → N) (p : M) (S : FiberModel A p) (T : FiberModel B (f p)) :
    letI := S.group; letI := S.module; letI := T.group; letI := T.module
    CoordinateTangent A p →ₗ[ℝ] CoordinateTangent B (f p) :=
  letI := S.group; letI := S.module; letI := T.group; letI := T.module
  let e := (hA p).choose
  let d := (hB (f p)).choose
  let E := S.coordinates e (hA p).choose_spec.1 (hA p).choose_spec.2
  let D := T.coordinates d (hB (f p)).choose_spec.1 (hB (f p)).choose_spec.2
  D.symm.toLinearMap.comp ((chartDerivative e d f p).toLinearMap.comp E.toLinearMap)

abbrev coordinateDifferentialType := type_of% @coordinateDifferential
noncomputable def coordinateDifferentialValue : coordinateDifferentialType.{u,v} :=
  @coordinateDifferential

def coordinateDifferential_specType : Prop :=
  ∀ {n m : ℕ} {a b : _root_.SmoothManifolds.ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)},
  ∀ (hA : IsContDiffAtlas 1 A) (hB : IsContDiffAtlas 1 B)
    (f : M → N) (p : M), ManifoldContDiffAt 1 A B f p →
    ∀ (S : FiberModel A p) (T : FiberModel B (f p)),
    letI := S.group; letI := S.module; letI := T.group; letI := T.module
    IsCoordinateDifferential f p S T (coordinateDifferential hA.1 hB.1 f p S T) ∧
    ∀ L, IsCoordinateDifferential f p S T L →
      L = coordinateDifferential hA.1 hB.1 f p S T

def coordinateDifferential_idType : Prop :=
  ∀ {n : ℕ} {a : _root_.SmoothManifolds.ModelKind} {M : Type u}
    [TopologicalSpace M] {A : Set (ModelChart n a M)},
  ∀ (hA : IsContDiffAtlas 1 A) (p : M) (S : FiberModel A p),
    letI := S.group; letI := S.module
    coordinateDifferential hA.1 hA.1 id p S S = LinearMap.id

def coordinateDifferential_compType : Prop :=
  ∀ {n m l : ℕ} {a b c : _root_.SmoothManifolds.ModelKind}
    {M : Type u} {N : Type v} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)} {C : Set (ModelChart l c P)},
  ∀ (hA : IsContDiffAtlas 1 A) (hB : IsContDiffAtlas 1 B) (hC : IsContDiffAtlas 1 C)
    (f : M → N) (g : N → P) (p : M),
    ManifoldContDiffAt 1 A B f p → ManifoldContDiffAt 1 B C g (f p) →
    ∀ (S : FiberModel A p) (T : FiberModel B (f p)) (U : FiberModel C (g (f p))),
    letI := S.group; letI := S.module; letI := T.group; letI := T.module
    letI := U.group; letI := U.module
    coordinateDifferential hA.1 hC.1 (g ∘ f) p S U =
      (coordinateDifferential hB.1 hC.1 g (f p) T U).comp
        (coordinateDifferential hA.1 hB.1 f p S T)

/-- Equality of map germs gives equality of differential values, with the
target fibers identified by equality of the base values. -/
def coordinateDifferential_germType : Prop :=
  ∀ {n m : ℕ} {a b : _root_.SmoothManifolds.ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)},
  ∀ (hA : IsContDiffAtlas 1 A) (hB : IsContDiffAtlas 1 B)
    (f g : M → N) (p : M) (_h : f =ᶠ[𝓝 p] g), ManifoldContDiffAt 1 A B f p →
    ∀ (S : FiberModel A p) (T : ∀ q, FiberModel B q) (z : CoordinateTangent A p),
      (⟨f p, coordinateDifferential hA.1 hB.1 f p S (T (f p)) z⟩ : TotalSpace B) =
        ⟨g p, coordinateDifferential hA.1 hB.1 g p S (T (g p)) z⟩

/-- A germ on an open neighborhood is computed using the restricted atlas.
The differential of the inclusion identifies the fibers in all their charts. -/
def coordinateDifferential_restrictType : Prop :=
  ∀ {n m : ℕ} {a b : _root_.SmoothManifolds.ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)},
  ∀ (hA : IsContDiffAtlas 1 A) (hB : IsContDiffAtlas 1 B)
    (s : Set M) (hs : IsOpen s)
    (f : M → N) (p : s), ManifoldContDiffAt 1 A B f p.val →
    ∀ (S : FiberModel A p.val) (S' : FiberModel (openSubsetAtlas A s hs) p)
      (T : FiberModel B (f p.val)),
    letI := S.group; letI := S.module; letI := S'.group; letI := S'.module
    letI := T.group; letI := T.module
    ∃ (hAs : IsContDiffAtlas 1 (openSubsetAtlas A s hs))
      (E : CoordinateTangent (openSubsetAtlas A s hs) p ≃ₗ[ℝ] CoordinateTangent A p.val),
      ManifoldContDiffAt 1 (openSubsetAtlas A s hs) B (fun q : s => f q.val) p ∧
      IsCoordinateDifferential (Subtype.val : s → M) p S' S E.toLinearMap ∧
      coordinateDifferential hAs.1 hB.1 (fun q : s => f q.val) p S' T =
        (coordinateDifferential hA.1 hB.1 f p.val S T).comp E.toLinearMap

/-- The differential on the chosen total spaces uses their very own fiber models. -/
noncomputable def tangentMap (D : Bundle A) (E : Bundle B) (hA : IsAtlas A)
    (hB : IsAtlas B) (f : M → N) (z : TotalSpace A) : TotalSpace B :=
  ⟨f z.1, coordinateDifferential hA hB f z.1 (D.fibers z.1) (E.fibers (f z.1)) z.2⟩

abbrev tangentMapType := type_of% @tangentMap
noncomputable def tangentMapValue : tangentMapType.{u,v} := @tangentMap

def tangentMap_coversType : Prop :=
  ∀ {n m : ℕ} {a b : _root_.SmoothManifolds.ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)},
  ∀ (D : Bundle A) (E : Bundle B) (hA : IsAtlas A) (hB : IsAtlas B) (f : M → N),
    projection B ∘ tangentMap D E hA hB f = f ∘ projection A

def tangentMap_chartType : Prop :=
  ∀ {n m : ℕ} {a b : _root_.SmoothManifolds.ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)},
  ∀ (hA : IsContDiffAtlas 1 A) (hB : IsContDiffAtlas 1 B)
    (D : Bundle A) (E : Bundle B) (f : M → N) (z : TotalSpace A),
    ManifoldContDiffAt 1 A B f z.1 →
    ∀ (e : ModelChart n a M) (d : ModelChart m b N) (he : e ∈ A) (hd : d ∈ B)
      (hz : z.1 ∈ e.source) (_hfz : f z.1 ∈ d.source),
      ((E.chart d hd) (tangentMap D E hA.1 hB.1 f z)).val =
        E.coordinates.linearEquiv ((d (f z.1)).val,
          chartDerivative e d f z.1 ((D.fibers z.1).coordinates e he hz z.2))

def tangentMap_regularType : Prop :=
  ∀ {n m : ℕ} {a b : _root_.SmoothManifolds.ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)},
  ∀ (r : ℕ), 1 ≤ r → ∀ (hA : IsContDiffAtlas r A) (hB : IsContDiffAtlas r B)
    (D : Bundle A) (E : Bundle B),
    @IsContDiffAtlas _ _ _ D.topology (r - 1 : ℕ) D.atlas →
    @IsContDiffAtlas _ _ _ E.topology (r - 1 : ℕ) E.atlas →
    ∀ f : M → N, ManifoldContDiff r A B f →
    @ManifoldContDiff _ _ _ _ _ _ D.topology E.topology
      (r - 1 : ℕ) D.atlas E.atlas (tangentMap D E hA.1 hB.1 f)

def tangentMap_idType : Prop :=
  ∀ {n : ℕ} {a : _root_.SmoothManifolds.ModelKind} {M : Type u}
    [TopologicalSpace M] {A : Set (ModelChart n a M)},
  ∀ (hA : IsContDiffAtlas 1 A) (D : Bundle A), tangentMap D D hA.1 hA.1 id = id

def tangentMap_compType : Prop :=
  ∀ {n m l : ℕ} {a b c : _root_.SmoothManifolds.ModelKind}
    {M : Type u} {N : Type v} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)} {C : Set (ModelChart l c P)},
  ∀ (hA : IsContDiffAtlas 1 A) (hB : IsContDiffAtlas 1 B) (hC : IsContDiffAtlas 1 C)
    (D : Bundle A) (E : Bundle B) (H : Bundle C) (f : M → N) (g : N → P),
    ManifoldContDiff 1 A B f → ManifoldContDiff 1 B C g →
    tangentMap D H hA.1 hC.1 (g ∘ f) =
      tangentMap E H hB.1 hC.1 g ∘ tangentMap D E hA.1 hB.1 f

section SmoothComparison
variable (S : SmoothManifold n a M) (T : SmoothManifold m b N)
  (U : SmoothManifold l c P)

/-- The linear comparison agrees with each intrinsic coordinate isomorphism
in every chart of the given smooth generating cover. -/
def IsSmoothFiberComparison (p : M) (F : FiberModel A p) :
    letI := F.group; letI := F.module
    (CoordinateTangent A p ≃ₗ[ℝ] TangentSpace S p) → Prop :=
  fun E => ∀ (e : ModelChart n a M) (he : e ∈ A) (hp : p ∈ e.source)
    (K : TangentSpace S p ≃ₗ[ℝ] Euclidean n), IsChartCoordinates S p e K →
      ∀ z, K (E z) = F.coordinates e he hp z

def smoothFiberComparison_existsType : Prop :=
  ∀ {n : ℕ} {a : _root_.SmoothManifolds.ModelKind} {M : Type u}
    [TopologicalSpace M] {A : Set (ModelChart n a M)},
  ∀ (S : SmoothManifold n a M), IsAtlas A → A ⊆ S.smoothStructure.val →
    ∀ (p : M) (F : FiberModel A p), letI := F.group; letI := F.module
    ∃! E : CoordinateTangent A p ≃ₗ[ℝ] TangentSpace S p, IsSmoothFiberComparison S p F E

variable (D : Bundle A) (E : Bundle B) (H : Bundle C)

/-- The total comparison acts over the identity by the given linear equivalences. -/
def comparisonEquiv (K : ∀ p, letI := (D.fibers p).group; letI := (D.fibers p).module
    CoordinateTangent A p ≃ₗ[ℝ] TangentSpace S p) :
    TotalSpace A ≃ _root_.SmoothManifolds.TangentBundleData.TotalSpace S where
  toFun z := ⟨z.1, K z.1 z.2⟩
  invFun z :=
    letI := (D.fibers z.1).group
    letI := (D.fibers z.1).module
    ⟨z.1, (K z.1).symm z.2⟩
  left_inv := by
    rintro ⟨p, v⟩
    let := (D.fibers p).group
    let := (D.fibers p).module
    exact congrArg (Sigma.mk p) ((K p).symm_apply_apply v)
  right_inv := by
    rintro ⟨p, v⟩
    let := (D.fibers p).group
    let := (D.fibers p).module
    exact congrArg (Sigma.mk p) ((K p).apply_symm_apply v)

abbrev comparisonEquivType := type_of% @comparisonEquiv
def comparisonEquivValue : comparisonEquivType.{u} := @comparisonEquiv

def smoothBundleComparisonType : Prop :=
  ∀ {n : ℕ} {a : _root_.SmoothManifolds.ModelKind} {M : Type u}
    [TopologicalSpace M] {A : Set (ModelChart n a M)},
  ∀ (S : SmoothManifold n a M), IsAtlas A → A ⊆ S.smoothStructure.val →
    ∀ (D : Bundle A) (G : TangentBundleStructure S)
      (K : ∀ p, letI := (D.fibers p).group; letI := (D.fibers p).module
        CoordinateTangent A p ≃ₗ[ℝ] TangentSpace S p),
    (∀ p, IsSmoothFiberComparison S p (D.fibers p) (K p)) →
    @IsContDiffAtlas _ _ _ D.topology (⊤ : ℕ∞) D.atlas ∧
    ∃ h : @Diffeomorph _ _ _ _ _ _ D.topology G.topology D.atlas G.smoothAtlas,
      @ContDiffDiffeomorph.toEquiv _ _ _ _ _ _ D.topology G.topology
        (⊤ : ℕ∞) D.atlas G.smoothAtlas h = comparisonEquiv S D K

/-- Conjugation by the fiber comparisons gives a linear map on the intrinsic
germ tangent spaces, with both endpoint comparisons taken at the base values. -/
noncomputable def germDifferential (hA : IsAtlas A) (hB : IsAtlas B) (f : M → N) (p : M)
    (F : FiberModel A p) (G : FiberModel B (f p))
    (K : letI := F.group; letI := F.module; CoordinateTangent A p ≃ₗ[ℝ] TangentSpace S p)
    (L : letI := G.group; letI := G.module; CoordinateTangent B (f p) ≃ₗ[ℝ] TangentSpace T (f p)) :
    TangentSpace S p →ₗ[ℝ] TangentSpace T (f p) :=
  letI := F.group; letI := F.module; letI := G.group; letI := G.module
  L.toLinearMap.comp ((coordinateDifferential hA hB f p F G).comp K.symm.toLinearMap)

abbrev germDifferentialType := type_of% @germDifferential
noncomputable def germDifferentialValue : germDifferentialType.{u,v} := @germDifferential

/-- The tangent map on the actual intrinsic germ fibers of the smooth endpoints. -/
noncomputable def germTangentMap (hA : IsAtlas A) (hB : IsAtlas B) (f : M → N)
    (K : ∀ p, letI := (D.fibers p).group; letI := (D.fibers p).module
      CoordinateTangent A p ≃ₗ[ℝ] TangentSpace S p)
    (L : ∀ q, letI := (E.fibers q).group; letI := (E.fibers q).module
      CoordinateTangent B q ≃ₗ[ℝ] TangentSpace T q) :
    _root_.SmoothManifolds.TangentBundleData.TotalSpace S →
      _root_.SmoothManifolds.TangentBundleData.TotalSpace T :=
  fun z => ⟨f z.1, germDifferential S T hA hB f z.1 (D.fibers z.1) (E.fibers (f z.1))
    (K z.1) (L (f z.1)) z.2⟩

abbrev germTangentMapType := type_of% @germTangentMap
noncomputable def germTangentMapValue : germTangentMapType.{u,v} := @germTangentMap

/-- After comparison, the total map is regular with both germ endpoints or
with just the source or just the target replaced by its germ bundle. -/
def germTangentMap_regularType : Prop :=
  ∀ {n m : ℕ} {a b : _root_.SmoothManifolds.ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)},
  ∀ (r : ℕ), 1 ≤ r → ∀ (hA : IsContDiffAtlas r A) (hB : IsContDiffAtlas r B)
    (D : Bundle A) (E : Bundle B),
    @IsContDiffAtlas _ _ _ D.topology (r - 1 : ℕ) D.atlas →
    @IsContDiffAtlas _ _ _ E.topology (r - 1 : ℕ) E.atlas →
    ∀ f : M → N, ManifoldContDiff r A B f →
    (∀ (S : SmoothManifold n a M) (G : TangentBundleStructure S)
      (K : ∀ p, letI := (D.fibers p).group; letI := (D.fibers p).module
        CoordinateTangent A p ≃ₗ[ℝ] TangentSpace S p),
      A ⊆ S.smoothStructure.val → (∀ p, IsSmoothFiberComparison S p (D.fibers p) (K p)) →
      @ManifoldContDiff _ _ _ _ _ _ G.topology E.topology (r - 1 : ℕ)
        G.smoothAtlas E.atlas (tangentMap D E hA.1 hB.1 f ∘ (comparisonEquiv S D K).symm)) ∧
    (∀ (T : SmoothManifold m b N) (J : TangentBundleStructure T)
      (L : ∀ q, letI := (E.fibers q).group; letI := (E.fibers q).module
        CoordinateTangent B q ≃ₗ[ℝ] TangentSpace T q),
      B ⊆ T.smoothStructure.val → (∀ q, IsSmoothFiberComparison T q (E.fibers q) (L q)) →
      @ManifoldContDiff _ _ _ _ _ _ D.topology J.topology (r - 1 : ℕ)
        D.atlas J.smoothAtlas (comparisonEquiv T E L ∘ tangentMap D E hA.1 hB.1 f)) ∧
    ∀ (S : SmoothManifold n a M) (T : SmoothManifold m b N)
      (G : TangentBundleStructure S) (J : TangentBundleStructure T)
      (K : ∀ p, letI := (D.fibers p).group; letI := (D.fibers p).module
        CoordinateTangent A p ≃ₗ[ℝ] TangentSpace S p)
      (L : ∀ q, letI := (E.fibers q).group; letI := (E.fibers q).module
        CoordinateTangent B q ≃ₗ[ℝ] TangentSpace T q),
      A ⊆ S.smoothStructure.val → B ⊆ T.smoothStructure.val →
      (∀ p, IsSmoothFiberComparison S p (D.fibers p) (K p)) →
      (∀ q, IsSmoothFiberComparison T q (E.fibers q) (L q)) →
      @ManifoldContDiff _ _ _ _ _ _ G.topology J.topology (r - 1 : ℕ)
        G.smoothAtlas J.smoothAtlas (germTangentMap S T D E hA.1 hB.1 f K L)

def germTangentMap_coversType : Prop :=
  ∀ {n m : ℕ} {a b : _root_.SmoothManifolds.ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)},
    ∀ (S : SmoothManifold n a M) (T : SmoothManifold m b N) (D : Bundle A) (E : Bundle B),
  ∀ (hA : IsAtlas A) (hB : IsAtlas B) (f : M → N)
    (K : ∀ p, letI := (D.fibers p).group; letI := (D.fibers p).module
      CoordinateTangent A p ≃ₗ[ℝ] TangentSpace S p)
    (L : ∀ q, letI := (E.fibers q).group; letI := (E.fibers q).module
      CoordinateTangent B q ≃ₗ[ℝ] TangentSpace T q),
    _root_.SmoothManifolds.TangentBundleData.projection T ∘
      germTangentMap S T D E hA hB f K L =
    f ∘ _root_.SmoothManifolds.TangentBundleData.projection S

def germTangentMap_idType : Prop :=
  ∀ {n : ℕ} {a : _root_.SmoothManifolds.ModelKind} {M : Type u}
    [TopologicalSpace M] {A : Set (ModelChart n a M)},
    ∀ (S : SmoothManifold n a M) (D : Bundle A),
  ∀ (hA : IsContDiffAtlas 1 A)
    (K : ∀ p, letI := (D.fibers p).group; letI := (D.fibers p).module
      CoordinateTangent A p ≃ₗ[ℝ] TangentSpace S p),
    germTangentMap S S D D hA.1 hA.1 id K K = id

def germTangentMap_compType : Prop :=
  ∀ {n m l : ℕ} {a b c : _root_.SmoothManifolds.ModelKind}
    {M : Type u} {N : Type v} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)} {C : Set (ModelChart l c P)},
    ∀ (S : SmoothManifold n a M) (T : SmoothManifold m b N) (U : SmoothManifold l c P)
      (D : Bundle A) (E : Bundle B) (H : Bundle C),
  ∀ (hA : IsContDiffAtlas 1 A) (hB : IsContDiffAtlas 1 B) (hC : IsContDiffAtlas 1 C)
    (f : M → N) (g : N → P), ManifoldContDiff 1 A B f → ManifoldContDiff 1 B C g →
    ∀ (K : ∀ p, letI := (D.fibers p).group; letI := (D.fibers p).module
        CoordinateTangent A p ≃ₗ[ℝ] TangentSpace S p)
      (L : ∀ q, letI := (E.fibers q).group; letI := (E.fibers q).module
        CoordinateTangent B q ≃ₗ[ℝ] TangentSpace T q)
      (R : ∀ t, letI := (H.fibers t).group; letI := (H.fibers t).module
        CoordinateTangent C t ≃ₗ[ℝ] TangentSpace U t),
      germTangentMap S U D H hA.1 hC.1 (g ∘ f) K R =
        germTangentMap T U E H hB.1 hC.1 g L R ∘ germTangentMap S T D E hA.1 hB.1 f K L

end SmoothComparison
end Maps

def germTangentMap_agrees_smoothType : Prop :=
  ∀ {n m : ℕ} {a b : _root_.SmoothManifolds.ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)}
    (hA : IsAtlas A) (hB : IsAtlas B), A ⊆ S.smoothStructure.val → B ⊆ T.smoothStructure.val →
    ∀ (D : Bundle A) (E : Bundle B) (f : M → N) (hf : IsSmoothMap S T f)
      (K : ∀ p, letI := (D.fibers p).group; letI := (D.fibers p).module
        CoordinateTangent A p ≃ₗ[ℝ] TangentSpace S p)
      (L : ∀ q, letI := (E.fibers q).group; letI := (E.fibers q).module
        CoordinateTangent B q ≃ₗ[ℝ] TangentSpace T q),
      (∀ p, IsSmoothFiberComparison S p (D.fibers p) (K p)) →
      (∀ q, IsSmoothFiberComparison T q (E.fibers q) (L q)) →
      germTangentMap S T D E hA hB f K L =
        _root_.SmoothManifolds.TangentBundleData.totalMap S T f
          (Specs.Geo06.TangentDifferential.differentialValue S T f hf)

end Specs.Geo06.FiniteRegularityTangent
