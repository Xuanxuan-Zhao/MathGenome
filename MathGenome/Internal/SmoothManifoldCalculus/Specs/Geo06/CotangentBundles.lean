import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothBundleOperations
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ConstantRankBundleMorphisms
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldMapClasses
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.Covectors

/-! Cotangent bundles, dual differentials, and restriction on the given smooth
structures (GEO-06 C02.05). The models include ordinary boundary and rank zero. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace Specs.Geo06.CotangentBundles

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.PartitionData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.CovectorData
  _root_.SmoothManifolds.ConstantRankData _root_.SmoothManifolds.FiniteRegularityData
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.FiniteRegularityTangent (germDifferentialValue IsSmoothFiberComparison)
open Set Filter
open scoped Topology

universe u

abbrev exists_cotangentType := Specs.SmoothManifolds.Ch05.BundleOperations.exists_cotangentType.{u}

abbrev coordinate_dual_frameType :=
  Specs.SmoothManifolds.Ch05.Covectors.coordinate_dual_frameType.{u}
abbrev differential_smoothType :=
  Specs.SmoothManifolds.Ch05.Covectors.differential_smoothType.{u}
abbrev differential_coordinatesType :=
  Specs.SmoothManifolds.Ch05.Covectors.differential_coordinatesType.{u}
abbrev zero_dimensionType :=
  Specs.SmoothManifolds.Ch05.Covectors.zero_dimensionType.{u}

section Maps

variable {n m : ℕ} {a b : ModelKind} {M P : Type u}
  [TopologicalSpace M] [TopologicalSpace P]
  (S : SmoothManifold n a M) (T : SmoothManifold m b P)

abbrev CotangentTotal := Bundle.TotalSpace (Euclidean n) (CotangentFiber S)

/-- A realization of the canonical pullback of the cotangent bundle. -/
abbrev PulledCotangent (C : CotangentBundle S) (f : P → M) :=
  letI := (cotangentSpace C).topology
  PullbackBundle (cotangentSpace C).bundle T f

/-- Dualization of the germ differential in the two actual tangent fibers. -/
def dualDifferential (f : P → M) (hf : IsSmoothMap T S f) (p : P) :
    CotangentFiber S (f p) →ₗ[ℝ] CotangentFiber T p where
  toFun := fun lam => lam.comp (differentialValue T S f hf p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev dualDifferentialType := type_of% @dualDifferential
def dualDifferentialValue : dualDifferentialType.{u} := @dualDifferential

def pullback_morphismType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]
    (S : SmoothManifold n a M) (T : SmoothManifold m b P)
    (C : CotangentBundle S) (D : CotangentBundle T) (f : P → M)
    (hf : IsSmoothMap T S f) (F : PulledCotangent S T C f),
  letI := (cotangentSpace C).topology
  letI := F.space.topology
  letI := (cotangentSpace D).topology
  ∃ L : SmoothBundleMorphism F.space.bundle (cotangentSpace D).bundle,
    ∀ p, L.linearMap p = dualDifferential S T f hf p

/-- The fiber block in the pulled-back ambient chart and the intrinsic chart. -/
def transposeCoordinates (A : Euclidean m →L[ℝ] Euclidean n) (w : Euclidean n) :
    Euclidean m :=
  fun j => ∑ k : Fin n, w k * A (Pi.single j 1) k

def pullback_chart_formulaType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]
    (S : SmoothManifold n a M) (T : SmoothManifold m b P)
    (C : CotangentBundle S) (D : CotangentBundle T) (f : P → M)
    (hf : IsSmoothMap T S f) (F : PulledCotangent S T C f),
  letI := (cotangentSpace C).topology
  letI := F.space.topology
  letI := (cotangentSpace D).topology
  ∀ (e : TangentIndex T) (d : TangentIndex S) (p : P),
    p ∈ e.val.source → f p ∈ d.val.source →
    ∀ (U : Set (Euclidean m)) (G : Euclidean m → Euclidean n),
      IsOpen U → (e.val p).val ∈ U → ContDiffOn ℝ (⊤ : ℕ∞) G U →
      (fun q => G (e.val q).val) =ᶠ[𝓝 p] (fun q => (d.val (f q)).val) →
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : Euclidean m × Euclidean n =>
          (z.1, transposeCoordinates (fderiv ℝ G z.1) z.2)) (U ×ˢ univ) ∧
      ∀ lam : CotangentFiber S (f p),
        (((cotangentSpace D).bundle.trivialization e)
          (⟨p, dualDifferential S T f hf p lam⟩)).2 =
        transposeCoordinates (fderiv ℝ G (e.val p).val)
          ((F.space.bundle.trivialization d) ⟨p, lam⟩).2

def pullback_smoothType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]
    (S : SmoothManifold n a M) (T : SmoothManifold m b P)
    (C : CotangentBundle S) (D : CotangentBundle T) (f : P → M)
    (hf : IsSmoothMap T S f) (α : OneForm C),
    IsOneForm D (fun p => dualDifferential S T f hf p (α.field (f p)))

def pullback_applyType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]
    (S : SmoothManifold n a M) (T : SmoothManifold m b P)
    (f : P → M) (hf : IsSmoothMap T S f) (α : CovectorField S)
    (p : P) (v : TangentSpace T p),
    dualDifferential S T f hf p (α (f p)) v = α (f p) (differentialValue T S f hf p v)

def pullback_differentialType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]
    (S : SmoothManifold n a M) (T : SmoothManifold m b P)
    (f : P → M) (hf : IsSmoothMap T S f) (g : M → ℝ)
    (hg : ScalarSmooth S.smoothStructure.val g),
    ∃ h : ScalarSmooth T.smoothStructure.val (g ∘ f),
      dFunction T (g ∘ f) h = fun p => dualDifferential S T f hf p (dFunction S g hg (f p))

def pullback_idType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (h : IsSmoothMap S S id) (p : M),
    dualDifferential S S id h p = LinearMap.id

/-- Along a diffeomorphism, total-space maps have inverse base maps and are
linear on the corresponding fibers. -/
def diffeomorphType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]
    (S : SmoothManifold n a M) (T : SmoothManifold m b P)
    (C : CotangentBundle S) (D : CotangentBundle T)
    (f : Diffeomorph T.smoothStructure.val S.smoothStructure.val),
  letI := (cotangentSpace C).topology
  letI := (cotangentSpace D).topology
  ∃ F : Diffeomorph (cotangentSpace C).bundle.totalManifold.smoothStructure.val
                    (cotangentSpace D).bundle.totalManifold.smoothStructure.val,
    (∀ z : CotangentTotal S, F.toEquiv z =
      ⟨f.toEquiv.symm z.proj, dualDifferential S T f.toEquiv f.contDiff_toFun
        (f.toEquiv.symm z.proj) ((f.toEquiv.apply_symm_apply z.proj).symm ▸ z.snd)⟩) ∧
    ∀ z : CotangentTotal T, F.toEquiv.symm z =
      ⟨f.toEquiv z.proj, dualDifferential T S f.toEquiv.symm f.contDiff_invFun
        (f.toEquiv z.proj) ((f.toEquiv.symm_apply_apply z.proj).symm ▸ z.snd)⟩

/-- Iterated pullback uses the canonical identity on the common fibers. Both
identifications are smooth, and under them the dual arrows compose in reverse. -/
def pullback_compType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]
    (S : SmoothManifold n a M) (T : SmoothManifold m b P)
    {k : ℕ} {c : ModelKind} {Q : Type u} [TopologicalSpace Q]
    (R : SmoothManifold k c Q) (C : CotangentBundle S)
    (f : P → M) (g : Q → P) (hf : IsSmoothMap T S f) (hg : IsSmoothMap R T g)
    (hfg : IsSmoothMap R S (f ∘ g)) (F : PulledCotangent S T C f)
    (H : PulledCotangent S R C (f ∘ g)),
  letI := (cotangentSpace C).topology
  letI := F.space.topology
  ∀ (G : PullbackBundle F.space.bundle R g),
    letI := H.space.topology
    letI := G.space.topology
    @IsSmoothMap _ _ _ _ _ _ H.space.topology G.space.topology
      H.space.bundle.totalManifold G.space.bundle.totalManifold id ∧
    @IsSmoothMap _ _ _ _ _ _ G.space.topology H.space.topology
      G.space.bundle.totalManifold H.space.bundle.totalManifold id ∧
    ∀ q, dualDifferential S R (f ∘ g) hfg q =
      (dualDifferential T R g hg q).comp (dualDifferential S T f hf (g q))

/-- Intrinsic finite-regularity differential obtained by transporting the
coordinate-quotient differential to the two canonical germ fibers. -/
noncomputable def finiteDifferential (f : P → M)
    (hT : IsAtlas T.smoothStructure.val) (hS : IsAtlas S.smoothStructure.val)
    (p : P) (E : FiberModel T.smoothStructure.val p)
    (F : FiberModel S.smoothStructure.val (f p))
    (K : letI := E.group; letI := E.module
      CoordinateTangent T.smoothStructure.val p ≃ₗ[ℝ] TangentSpace T p)
    (L : letI := F.group; letI := F.module
      CoordinateTangent S.smoothStructure.val (f p) ≃ₗ[ℝ] TangentSpace S (f p)) :
    TangentSpace T p →ₗ[ℝ] TangentSpace S (f p) :=
  germDifferentialValue T S hT hS f p E F K L

abbrev finiteDifferentialType := type_of% @finiteDifferential
noncomputable def finiteDifferentialValue : finiteDifferentialType.{u} := @finiteDifferential

/-- The comparison data required by the finite differential exist on every
given smooth manifold and identify its full tangent fibers. -/
def finiteComparison_existsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (p : M),
    ∃ F : FiberModel S.smoothStructure.val p,
      letI := F.group; letI := F.module
      ∃ K : CoordinateTangent S.smoothStructure.val p ≃ₗ[ℝ] TangentSpace S p,
        IsSmoothFiberComparison S p F K

/-- C¹ pullback applies even to arbitrary C¹ maps. In particular it applies to
immersed and embedded inclusions with their given manifold topologies. -/
def continuous_restrictionType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]
    (S : SmoothManifold n a M) (T : SmoothManifold m b P)
    (C : CotangentBundle S) (D : CotangentBundle T) (f : P → M),
    ManifoldContDiff 1 T.smoothStructure.val S.smoothStructure.val f →
    ∀ (E : ∀ p : P, FiberModel T.smoothStructure.val p)
      (F : ∀ q : M, FiberModel S.smoothStructure.val q)
      (K : ∀ p, letI := (E p).group; letI := (E p).module
        CoordinateTangent T.smoothStructure.val p ≃ₗ[ℝ] TangentSpace T p)
      (L : ∀ q, letI := (F q).group; letI := (F q).module
        CoordinateTangent S.smoothStructure.val q ≃ₗ[ℝ] TangentSpace S q),
      (∀ p, IsSmoothFiberComparison T p (E p) (K p)) →
      (∀ q, IsSmoothFiberComparison S q (F q) (L q)) →
    ∀ α : CovectorField S,
    letI := (cotangentSpace C).topology
    letI := (cotangentSpace D).topology
    Continuous (fun q => (⟨q, α q⟩ : CotangentTotal S)) →
    Continuous (fun p => (⟨p, (ambientRestriction S f α p).comp
      (finiteDifferential S T f T.smoothStructure.property.1.1
        S.smoothStructure.property.1.1 p (E p) (F (f p)) (K p) (L (f p)))⟩ :
      CotangentTotal T))

/-- When the inclusion is smooth, the finite differential on the canonical
fibers is the germ differential. This gives agreement on all ambient covectors
and hence on both the smooth morphism and pulled-back sections. -/
def finiteDifferential_agrees_smoothType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]
    (S : SmoothManifold n a M) (T : SmoothManifold m b P)
    (f : P → M) (hf : IsSmoothMap T S f) (p : P)
    (E : FiberModel T.smoothStructure.val p)
    (F : FiberModel S.smoothStructure.val (f p))
    (K : letI := E.group; letI := E.module
      CoordinateTangent T.smoothStructure.val p ≃ₗ[ℝ] TangentSpace T p)
    (L : letI := F.group; letI := F.module
      CoordinateTangent S.smoothStructure.val (f p) ≃ₗ[ℝ] TangentSpace S (f p)),
    IsSmoothFiberComparison T p E K → IsSmoothFiberComparison S (f p) F L →
    finiteDifferential S T f T.smoothStructure.property.1.1
        S.smoothStructure.property.1.1 p E F K L =
      differentialValue T S f hf p

/-- Intrinsic restriction uses the given topology on the submanifold. The
evaluation formula characterizes the field independently of the fiber
comparisons, and reduces to smooth pullback for a smooth inclusion. -/
def inclusion_restrictionType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    {s : Set M} {t : TopologicalSpace s}
    (S : SmoothManifold n a M) (T : @SmoothManifold m b s t)
    (C : CotangentBundle S) (D : CotangentBundle T),
    letI : TopologicalSpace s := t
    (Specs.Geo06.ManifoldMapClasses.IsContDiffImmersedInclusionValue
        T.smoothStructure.val S.smoothStructure.val 1 ∨
      Specs.Geo06.ManifoldMapClasses.IsContDiffEmbeddedInclusionValue
        T.smoothStructure.val S.smoothStructure.val 1) →
    ∀ α : CovectorField S,
    letI := (cotangentSpace C).topology
    letI := (cotangentSpace D).topology
    Continuous (fun p => (⟨p, α p⟩ : CotangentTotal S)) →
    ∃! β : CovectorField T,
      Continuous (fun p => (⟨p, β p⟩ : CotangentTotal T)) ∧
      (∀ (p : s) (E : FiberModel T.smoothStructure.val p)
          (F : FiberModel S.smoothStructure.val p.val)
          (K : letI := E.group; letI := E.module
            CoordinateTangent T.smoothStructure.val p ≃ₗ[ℝ] TangentSpace T p)
          (L : letI := F.group; letI := F.module
            CoordinateTangent S.smoothStructure.val p.val ≃ₗ[ℝ] TangentSpace S p.val),
        IsSmoothFiberComparison T p E K → IsSmoothFiberComparison S p.val F L →
        β p = (ambientRestriction S Subtype.val α p).comp
          (finiteDifferential S T Subtype.val T.smoothStructure.property.1.1
            S.smoothStructure.property.1.1 p E F K L)) ∧
      ∀ hi : IsSmoothMap T S Subtype.val,
        β = fun p => dualDifferential S T Subtype.val hi p (α p.val)

end Maps

end Specs.Geo06.CotangentBundles
