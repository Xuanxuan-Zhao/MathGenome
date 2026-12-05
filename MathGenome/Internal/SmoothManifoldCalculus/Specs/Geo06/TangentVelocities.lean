import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentDerivations
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.IntrinsicBoundary
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Curve velocities in the germ tangent space of GEO-06 C02.01. -/
namespace Specs.Geo06.TangentVelocities

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.TangentData
open Specs.Geo06.TangentDerivations (ChartChangeExtension ChartGermExtension CompatibleChartAt)
open Set Filter
open scoped Topology

universe u

open Specs.SmoothManifolds.Tangent.Models in
abbrev CurveSideType := Specs.SmoothManifolds.Tangent.Models.CurveSideType
abbrev CurveSideValue : CurveSideType := CurveSide

abbrev curveParameterSetType := Specs.SmoothManifolds.Tangent.Models.curveParameterSetType
abbrev curveParameterSetValue : curveParameterSetType := curveParameterSet

abbrev CurveSmoothAtType := Specs.SmoothManifolds.Tangent.Models.CurveSmoothAtType.{u}
abbrev CurveSmoothAtValue : CurveSmoothAtType.{u} := @CurveSmoothAt

abbrev CurveRepresentsDerivationType :=
  Specs.SmoothManifolds.Tangent.Models.CurveRepresentsDerivationType.{u}
abbrev CurveRepresentsDerivationValue : CurveRepresentsDerivationType.{u} :=
  @CurveRepresentsDerivation

/-- A velocity uses the neighborhood within the specified time domain.
In each case there are arbitrarily close permitted times distinct from zero. -/
def uniqueDiff_curveParameterSetType : Prop :=
  ∀ s : CurveSide, UniqueDiffWithinAt ℝ (curveParameterSet s) 0 ∧
    (𝓝[curveParameterSet s \ {0}] (0 : ℝ)) ≠ ⊥

abbrev smooth_curve_defines_derivationType :=
  Specs.SmoothManifolds.Tangent.Models.smooth_curve_defines_derivationType.{u}

abbrev every_derivation_is_curve_velocityType :=
  Specs.SmoothManifolds.Tangent.Models.every_derivation_is_curve_velocityType.{u}

abbrev curve_velocity_chart_independentType :=
  Specs.SmoothManifolds.Tangent.Models.curve_velocity_chart_independentType.{u}

/-- In any compatible chart the derivatives of the coordinates are exactly
the evaluations of the velocity derivation on the coordinate germs. -/
def curve_velocity_coordinatesType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (p : M) (e : ModelChart n b M),
    CompatibleChartAt S p e →
    ∀ (s : CurveSide) (c : ℝ → M) (D : TangentSpace S p),
    CurveRepresentsDerivation S p s c D →
    ∀ (coords : Fin n → SmoothGerm S p) (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n),
    (∀ i, (coords i).val = Germ.ofFun (fun y => (e y).val i)) →
    (∀ D i, E D i = D.val (coords i)) →
    HasDerivWithinAt (fun t => (e (c t)).val) (E D) (curveParameterSet s) 0

/-- The velocity transforms by the Jacobian of every ambient representative
of the transition. The same statement applies to each time convention. -/
def curve_velocity_changeType : Prop :=
  ∀ {n : ℕ} {a b d : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (p : M) (e : ModelChart n b M) (k : ModelChart n d M)
    (s : CurveSide) (c : ℝ → M),
    CurveSmoothAt S p s c →
    ∀ (F : Euclidean n → Euclidean n), ChartChangeExtension p e k F →
    ∀ v : Euclidean n,
      HasDerivWithinAt (fun t => (e (c t)).val) v (curveParameterSet s) 0 →
      HasDerivWithinAt (fun t => (k (c t)).val)
        (fderiv ℝ F (e p).val v) (curveParameterSet s) 0

/-- The affine line lifts to a smooth manifold curve on any permitted time
side on which it lies locally in the chart model. -/
def straight_coordinate_curveType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (p : M) (e : ModelChart n b M),
    CompatibleChartAt S p e →
    ∀ (s : CurveSide) (v : Euclidean n),
    (∀ᶠ t in 𝓝[curveParameterSet s] (0 : ℝ), (e p).val + t • v ∈ modelSet n b) →
    ∃ c : ℝ → M, CurveSmoothAt S p s c ∧
      (fun t => (e (c t)).val) =ᶠ[𝓝[curveParameterSet s] (0 : ℝ)]
        (fun t => (e p).val + t • v) ∧
      HasDerivWithinAt (fun t => (e (c t)).val) v (curveParameterSet s) 0

/-- Every tangent vector has a two-sided straight representative at an interior point. -/
def interior_derivation_has_twoSided_curveType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (p : M), p ∈ manifoldInterior S →
    ∀ D : TangentSpace S p,
    ∃ (e : ModelChart n a M) (v : Euclidean n) (c : ℝ → M),
      e ∈ S.smoothStructure.val ∧ p ∈ e.source ∧ (e p).val ∈ interior (modelSet n a) ∧
      CurveRepresentsDerivation S p .twoSided c D ∧
      (fun t => (e (c t)).val) =ᶠ[𝓝 (0 : ℝ)] (fun t => (e p).val + t • v) ∧
      HasDerivAt (fun t => (e (c t)).val) v 0

/-- The straight ambient line acts on every smooth germ by its derivative.
It lifts to the same straight curve in the manifold on at least one nontrivial
half-interval. This also applies at interior points and in dimension zero. -/
def ambient_and_oneSided_derivation_realizationType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (p : M) (e : ModelChart n b M),
    CompatibleChartAt S p e → ∀ D : TangentSpace S p,
    ∃ (v : Euclidean n) (s : CurveSide) (c : ℝ → M),
      (s = .forward ∨ s = .backward) ∧
      (∀ (g : SmoothGerm S p) (F : Euclidean n → ℝ),
        ChartGermExtension S p e g F →
        HasDerivAt (fun t : ℝ => F ((e p).val + t • v)) (D.val g) 0) ∧
      CurveRepresentsDerivation S p s c D ∧
      (fun t => (e (c t)).val) =ᶠ[𝓝[curveParameterSet s] (0 : ℝ)]
        (fun t => (e p).val + t • v) ∧
      HasDerivWithinAt (fun t => (e (c t)).val) v (curveParameterSet s) 0

/-- For each of the two time directions the velocities of actual curves span
the full derivation space, in particular at every boundary point. -/
def oneSided_curve_velocities_spanType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (p : M) (s : CurveSide), (s = .forward ∨ s = .backward) →
    Submodule.span ℝ {D : TangentSpace S p | ∃ c, CurveRepresentsDerivation S p s c D} = ⊤

end Specs.Geo06.TangentVelocities
