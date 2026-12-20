import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Tangent.Differential
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch04.ParametricTransversality
import Mathlib.Analysis.Calculus.VectorField

set_option autoImplicit false
noncomputable section

namespace Geo0702.Immersion.LocalPrimitive

open SmoothManifolds ModelData AtlasData TangentData DifferentialData ParametricTransversalityData
open Set

universe u

/-- The closedness equation written in a chart, with the ordinary coordinate
Lie bracket. Fields are represented by functions smooth on the chart domain. -/
def ClosedOn {n d : ℕ} (s : Set (Euclidean n))
    (θ : Euclidean n → Euclidean n →L[ℝ] Euclidean d) : Prop :=
  ∀ (X Y : Euclidean n → Euclidean n), ContDiffOn ℝ (⊤ : ℕ∞) X s →
    ContDiffOn ℝ (⊤ : ℕ∞) Y s → ∀ x ∈ s,
    fderiv ℝ (fun y => θ y (Y y)) x (X x) -
      fderiv ℝ (fun y => θ y (X y)) x (Y x) -
      θ x (VectorField.lieBracket ℝ X Y x) = 0

/-- Intrinsic differential with the target tangent space expressed in the
standard coordinates of Euclidean space. -/
def HasEuclideanDifferential {n d : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (T : SmoothManifold d .euclidean (ULift.{u} (Euclidean d)))
    (f : M → Euclidean d) (p : M) (A : TangentSpace S p →ₗ[ℝ] Euclidean d) : Prop :=
  ∃ (L : TangentSpace S p →ₗ[ℝ] TangentSpace T (ULift.up (f p)))
    (F : TangentSpace T (ULift.up (f p)) ≃ₗ[ℝ] Euclidean d),
    IsDifferential S T (ULift.up ∘ f) p L ∧ IsChartCoordinates T (ULift.up (f p)) (liftedEuclideanChart d) F ∧
      F.toLinearMap.comp L = A

/-- The portion of a chart source over an ambient coordinate set. -/
def ChartDomain {n : ℕ} {M : Type u} [TopologicalSpace M]
    (e : ModelChart n .euclidean M) (s : Set (Euclidean n)) : Set M :=
  e.source ∩ (fun q => (e q).val) ⁻¹' s

end Geo0702.Immersion.LocalPrimitive

namespace Specs.Geo0702.Immersion.LocalPrimitive

open _root_.Geo0702.Immersion.LocalPrimitive
open _root_.SmoothManifolds ModelData AtlasData MapData TangentData DifferentialData ParametricTransversalityData
open Set Filter
open scoped Topology

universe u

def CoordinatePrimitive : Prop :=
  ∀ {n d : ℕ} (s : Set (Euclidean n))
    (θ : Euclidean n → Euclidean n →L[ℝ] Euclidean d),
    IsOpen s → Convex ℝ s → ContDiffOn ℝ (⊤ : ℕ∞) θ s → ClosedOn s θ →
      ∃ f : Euclidean n → Euclidean d, ContDiffOn ℝ (⊤ : ℕ∞) f s ∧
        ∀ x ∈ s, HasFDerivAt f (θ x) x

def IntrinsicJacobian : Prop :=
  ∀ {n d : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (T : SmoothManifold d .euclidean (ULift.{u} (Euclidean d))),
    liftedEuclideanChart d ∈ T.smoothStructure.val →
    ∀ (e : ModelChart n .euclidean M), e ∈ S.smoothStructure.val →
    ∀ (f : M → Euclidean d) (p : M), p ∈ e.source →
    ∀ (s : Set (Euclidean n)) (H : Euclidean n → Euclidean d),
    IsOpen s → (e p).val ∈ s → ContDiffOn ℝ (⊤ : ℕ∞) H s →
    (fun q => H (e q).val) =ᶠ[𝓝 p] f →
    ∀ (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n), IsChartCoordinates S p e E →
      ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val (ULift.up ∘ f) p ∧
      HasEuclideanDifferential S T f p ((fderiv ℝ H (e p).val).toLinearMap.comp E.toLinearMap)

def ChartPrimitive : Prop :=
  ∀ {n d : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (T : SmoothManifold d .euclidean (ULift.{u} (Euclidean d))),
    liftedEuclideanChart d ∈ T.smoothStructure.val →
    ∀ (e : ModelChart n .euclidean M), e ∈ S.smoothStructure.val →
    ∀ (p : M), p ∈ e.source → ∀ r : ℝ, 0 < r →
    Metric.ball (e p).val r ⊆ Subtype.val '' e.target →
    ∀ (θ : Euclidean n → Euclidean n →L[ℝ] Euclidean d),
      ContDiffOn ℝ (⊤ : ℕ∞) θ (Metric.ball (e p).val r) →
      ClosedOn (Metric.ball (e p).val r) θ →
      ∃ (ρ : ℝ) (f : M → Euclidean d), 0 < ρ ∧ ρ < r ∧
        let U := ChartDomain e (Metric.ball (e p).val ρ)
        IsOpen U ∧ p ∈ U ∧ ManifoldSmoothOn S.smoothStructure.val T.smoothStructure.val (ULift.up ∘ f) U ∧
        ∀ q ∈ U, ∀ (E : TangentSpace S q ≃ₗ[ℝ] Euclidean n), IsChartCoordinates S q e E →
          HasEuclideanDifferential S T f q ((θ (e q).val).toLinearMap.comp E.toLinearMap)

def PrimitiveUniqueness : Prop :=
  ∀ {n d : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (T : SmoothManifold d .euclidean (ULift.{u} (Euclidean d))),
    liftedEuclideanChart d ∈ T.smoothStructure.val →
    ∀ (U : Set M), IsOpen U → IsPreconnected U →
    ∀ (f g : M → Euclidean d),
    ManifoldSmoothOn S.smoothStructure.val T.smoothStructure.val (ULift.up ∘ f) U →
    ManifoldSmoothOn S.smoothStructure.val T.smoothStructure.val (ULift.up ∘ g) U →
    (∀ p ∈ U, ∃ A : TangentSpace S p →ₗ[ℝ] Euclidean d,
      HasEuclideanDifferential S T f p A ∧ HasEuclideanDifferential S T g p A) →
    ∃ a : Euclidean d, EqOn f (fun x => g x + a) U

end Specs.Geo0702.Immersion.LocalPrimitive
