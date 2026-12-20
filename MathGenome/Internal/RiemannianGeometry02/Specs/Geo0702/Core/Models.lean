import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Metric
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.KillingHopf

set_option autoImplicit false

namespace Specs.Geo0702.Core.Models

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.FrameData
open P202.SpaceFormData P202.MetricData P202.ConnectionData P202.CurvatureData
  P202.LeviCivitaData P202.CompletenessData P202.ConstantCurvaturePolarData
  P202.ModelPolarData P202.KillingHopfData

universe u v

/-- The radius of either nonflat quadric. -/
noncomputable def radiusValue (c : ℝ) : ℝ := 1 / Real.sqrt |c|
abbrev RadiusType := ℝ → ℝ

def SphericalQuadric : Prop :=
  ∀ (n : ℕ) (c : ℝ), 0 < c → ∀ y : E (n + 1),
    y ∈ Metric.sphere (0 : E (n + 1)) (radiusValue c) ↔ inner ℝ y y = 1 / c

def FutureQuadric : Prop :=
  ∀ (n : ℕ) (c : ℝ), c < 0 → ∀ y : P202.HyperboloidData.Ambient n,
    y ∈ P202.HyperboloidData.upperSheet n (radiusValue c) ↔
      P202.HyperboloidData.lorentz y y = 1 / c ∧ 0 < y.2

/-- The sphere inclusion differential in the actual ambient linear coordinates. -/
abbrev SphericalDifferentialType :=
  ∀ {n : ℕ} {a : ℝ} {A : EuclideanModel (n + 1)}
    (B : SphericalModel n a A) (p : Sphere n a),
    TangentSpace B.manifold p →ₗ[ℝ] E (n + 1)

noncomputable def sphericalDifferentialValue : SphericalDifferentialType :=
  fun {_n} {_a} {A} B p => (A.coordinates p.val).toLinearMap.comp (B.inclusion.differential p)

def SphericalDifferentialSpec : Prop :=
  ∀ {n : ℕ} {a : ℝ} {A : EuclideanModel (n + 1)}
    (B : SphericalModel n a A) (p : Sphere n a),
    Function.Injective (sphericalDifferentialValue B p) ∧
    Set.range (sphericalDifferentialValue B p) = {v | inner ℝ p.val v = 0} ∧
    ∀ v w, pairing B.metric p v w =
      inner ℝ (sphericalDifferentialValue B p v) (sphericalDifferentialValue B p w)

open P202.HyperboloidData in
/-- The differential of the upper sheet inclusion, with ambient coordinate functions. -/
abbrev HyperboloidDifferentialType :=
  ∀ {n : ℕ} {a : ℝ} (S : SmoothManifold n .euclidean (Hyperboloid n a))
    (p : Hyperboloid n a), TangentSpace S p →ₗ[ℝ] Ambient n

open P202.HyperboloidData in
noncomputable def hyperboloidDifferentialValue : HyperboloidDifferentialType :=
  fun S p =>
    { toFun := ambientDifferential S p
      map_add' := fun v w => Prod.ext
        (funext fun i => map_add (scalarDerivative S (fun q => q.val.1 i) p) v w)
        (map_add (scalarDerivative S (fun q => q.val.2) p) v w)
      map_smul' := fun r v => Prod.ext
        (funext fun i => map_smul (scalarDerivative S (fun q => q.val.1 i) p) r v)
        (map_smul (scalarDerivative S (fun q => q.val.2) p) r v) }

open P202.HyperboloidData in
/-- Smooth upper sheet with its literal induced metric and tangent hyperplanes. -/
structure HyperboloidModel (n : ℕ) (a : ℝ) where
  manifold : SmoothManifold n .euclidean (Hyperboloid n a)
  chart : HasProjectionChart manifold
  inclusion_smooth : ∀ p : Hyperboloid n a,
    VectorSmoothAt manifold.smoothStructure.val Subtype.val p
  metric : RiemannianMetric manifold
  tangent : ∀ p, Function.Injective (hyperboloidDifferentialValue manifold p) ∧
    Set.range (hyperboloidDifferentialValue manifold p) = tangentPlane p.val
  induced : IsInduced metric

abbrev HyperboloidModelType := ℕ → ℝ → Type
abbrev hyperboloidModelValue : HyperboloidModelType := HyperboloidModel

/-- Literal Euclidean and spherical models, available also in dimensions zero and one. -/
def EuclideanSphericalExists : Prop :=
  ∀ (n : ℕ) (a : ℝ), 0 < a →
    Nonempty (EuclideanModel n) ∧
      ∃ A : EuclideanModel (n + 1), Nonempty (SphericalModel n a A)

def HyperboloidExists : Prop :=
  ∀ (n : ℕ) (a : ℝ), 0 < a → Nonempty (HyperboloidModel n a)

abbrev ScaleMetricType := ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n k M}, RiemannianMetric S → (r : ℝ) → 0 < r → RiemannianMetric S

/-- Multiplication of a smooth metric by a positive constant. -/
noncomputable def scaleMetricValue : ScaleMetricType.{u} :=
  fun g r hr =>
    { form := fun p => r • g.form p
      symmetric := by
        intro p x y
        simpa only [LinearMap.smul_apply, smul_eq_mul] using
          congrArg (r * ·) (g.symmetric p x y)
      positive := by
        intro p x hx
        simpa only [LinearMap.smul_apply, smul_eq_mul] using mul_pos hr (g.positive p x hx)
      smooth := by
        intro i j k p hp
        obtain ⟨hcont, hlocal⟩ := g.smooth i j k p hp
        simp only [LinearMap.smul_apply, smul_eq_mul]
        refine ⟨continuousAt_const.mul hcont, ?_⟩
        intro c hc hpc
        obtain ⟨W, hW, hpW, F, hF, hagree⟩ := hlocal c hc hpc
        exact ⟨W, hW, hpW, (r * F ·), contDiffOn_const.mul hF,
          hagree.mono fun _ heq => congrArg (r * ·) heq⟩ }

/-- A complete simply connected space form with a smooth isometry to the
appropriate literal model, expressed in the universe of the given source. -/
structure SpaceForm (n : ℕ) (c : ℝ) where
  carrier : Type u
  topology : TopologicalSpace carrier
  manifold : @SmoothManifold n .euclidean carrier topology
  metric : RiemannianMetric manifold
  connection : Connection (tangentBundle manifold)
  curvature : CurvatureTensor manifold
  simply_connected : @SimplyConnectedSpace carrier topology
  leviCivita : IsLeviCivita metric connection
  represents : RepresentsCurvature connection curvature
  constant_sectional : ConstantSectional metric curvature c
  complete : LengthMetricComplete metric
  standard : IsStandardModel manifold metric c

abbrev SpaceFormType := ℕ → ℝ → Type (u + 1)
abbrev spaceFormValue : SpaceFormType.{u} := SpaceForm.{u}

def SpaceFormExists : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ c : ℝ, Nonempty (SpaceForm.{u} n c)

/-- The differential of the transporting isometry is a linear isomorphism on
each actual tangent space and preserves the pairings. -/
def CrossIsometryDifferential : Prop :=
  ∀ {n : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
    {g : RiemannianMetric S} {h : RiemannianMetric T} (e : CrossIsometry S T g h) (p : M),
    ∃ L : TangentSpace S p ≃ₗ[ℝ] TangentSpace T (e.homeomorph p),
      L.toLinearMap = e.linear p ∧
      ∀ x y, pairing h (e.homeomorph p) (L x) (L y) = pairing g p x y

end Specs.Geo0702.Core.Models
