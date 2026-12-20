import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch06.MaximalFlow
import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch06.CkDependence

/-! Flow interfaces in the intrinsic boundaryless atlases. -/

set_option autoImplicit false

open Set
open scoped ContDiff

namespace Geo0702.FlowData
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.AtlasData
open SmoothManifolds.TangentData SmoothManifolds.TangentBundleData

universe u v

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {P : Type v}

/-- Time and the fixed parameter are included in the open ODE domain. -/
structure TimeDependentField (B : TangentBundleStructure S) (P : Type v)
    [NormedAddCommGroup P] [NormedSpace ℝ P] where
  domain : Set ((ℝ × M) × P)
  isOpen_domain : IsOpen domain
  val : (t : ℝ) → (x : M) → P → TangentSpace S x
  smooth : ∀ (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val),
    ∃ f : (ℝ × Euclidean n) × P → Euclidean n,
      ContDiffOn ℝ ∞ f
        {q | (⟨q.1.2, mem_univ _⟩ : ModelSpace n .euclidean) ∈ e.target ∧
          ((q.1.1, e.symm ⟨q.1.2, mem_univ _⟩), q.2) ∈ domain} ∧
      ∀ (t : ℝ) (x : M) (p : P) (hx : x ∈ e.source), ((t, x), p) ∈ domain →
        f ((t, (e x).val), p) = B.fiberCoordinates.equiv e he x hx (val t x p)

/-- The equation on the manifold uses the same intrinsic coordinates as
autonomous integral curves, with one parameter held fixed. -/
def IsTimeDependentIntegralCurveOn [NormedAddCommGroup P] [NormedSpace ℝ P]
    {B : TangentBundleStructure S} (X : TimeDependentField B P) (p : P)
    (I : Set ℝ) (γ : ℝ → M) : Prop :=
  ContinuousOn γ I ∧ (∀ t ∈ I, ((t, γ t), p) ∈ X.domain) ∧
    ∀ t ∈ I, ∀ (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
      (ht : γ t ∈ e.source),
      ContDiffAt ℝ ∞ (fun s => (e (γ s)).val) t ∧
      HasDerivAt (fun s => (e (γ s)).val)
        (B.fiberCoordinates.equiv e he (γ t) ht (X.val t (γ t) p)) t

end Geo0702.FlowData

namespace Specs.Geo0702.Core.Flow
open _root_.Geo0702.FlowData
open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
open _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.VectorFieldData
open _root_.SmoothManifolds.IntegralCurveData _root_.SmoothManifolds.MaximalFlowData
open _root_.D13Unified

universe u v

/-- The entire autonomous flow interface, with uniqueness on the actual interval. -/
def AutonomousFlow : Prop :=
  Specs.SmoothManifolds.Ch06.MaximalFlow.maximal_family_existsType.{u} ∧
  Specs.SmoothManifolds.Ch06.MaximalIntegralCurves.maximal_uniqueType.{u} ∧
  Specs.SmoothManifolds.Ch06.MaximalFlow.domain_open_smoothType.{u} ∧
  Specs.SmoothManifolds.Ch06.MaximalFlow.lifespan_flow_lawType.{u} ∧
  Specs.SmoothManifolds.Ch06.MaximalFlow.time_diffeomorphType.{u}

/-- A common two-sided time interval and a smooth solution in the chosen chart.
Initial time, state and parameter can all vary across the open set of initial
data. The parameter stays fixed along each trajectory. The lifted curve
satisfies the intrinsic equation in every chart meeting it. -/
def LocalTimeDependentFlow : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (S : SmoothManifold n .euclidean M) (B : TangentBundleStructure S)
    (X : TimeDependentField B P) (e : ModelChart n .euclidean M)
    (_he : e ∈ S.smoothStructure.val) (t₀ : ℝ) (x₀ : M) (p₀ : P),
    x₀ ∈ e.source → ((t₀, x₀), p₀) ∈ X.domain →
    ∃ (T : Set ℝ) (U : Set ((ℝ × Euclidean n) × P)),
      IsOpen T ∧ t₀ ∈ T ∧ OrdConnected T ∧ IsOpen U ∧ ((t₀, (e x₀).val), p₀) ∈ U ∧
      ∃ y : ℝ × ((ℝ × Euclidean n) × P) → Euclidean n,
        ContDiffOn ℝ ∞ y (T ×ˢ U) ∧
        ∀ q ∈ U, q.1.1 ∈ T ∧ y (q.1.1, q) = q.1.2 ∧
          (∀ t ∈ T, (⟨y (t, q), mem_univ _⟩ : ModelSpace n .euclidean) ∈ e.target) ∧
          IsTimeDependentIntegralCurveOn X q.2 T
            (fun t => e.symm ⟨y (t, q), mem_univ _⟩)

/-- Even arbitrarily late visits to a compact set suffice for continuation.
The closure hypothesis treats left and right endpoints together. -/
def CompactManifoldContinuation : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (B : TangentBundleStructure S)
    (X : SmoothField B) (F : CurveFamily M), IsMaximalFamily X F →
    ∀ (x : M) (b : ℝ) (K : Set M), IsCompact K →
      b ∈ closure {t | t ∈ (F.interval x).carrier ∧ F.curve x t ∈ K} →
      b ∈ (F.interval x).carrier

/-- Continuation for a chart ODE on its original open time-state domain.
This also applies to a fixed parameter slice. The extension contains the
whole given interval as well as an open neighborhood of the finite endpoint. -/
def CompactODEContinuation : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ODE E), Specs.D13Unified.Ch03.LocalLipschitz.locallyLipschitzInStateValue F →
    ∀ (I : OpenTimeInterval) (x : ℝ → E),
      Specs.D13Unified.Ch01.SolutionConcepts.classicalSolutionOnValue F I x →
    ∀ (b : ℝ) (K : Set (ℝ × E)), IsCompact K → K ⊆ F.domain →
      b ∈ closure {t | t ∈ I.carrier ∧ (t, x t) ∈ K} →
      ∃ (J : OpenTimeInterval) (y : ℝ → E),
        b ∈ J.carrier ∧ I.carrier ⊆ J.carrier ∧ EqOn y x I.carrier ∧
        Specs.D13Unified.Ch01.SolutionConcepts.classicalSolutionOnValue F J y

end Specs.Geo0702.Core.Flow
