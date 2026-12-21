import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.FrameInterpolation

open scoped Manifold ContDiff Topology
open Set Filter Bundle
open Specs.GeoEleven.FrameCharts Specs.GeoEleven.FrameInterpolation Specs.GeoEleven.IsometryFrames

namespace Specs.GeoEleven.FrameSecantField

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "I" => 𝓘(ℝ, E)
local notation "B" => frameModel E
local notation "A" => E × (E →L[ℝ] E)

/-- The spatial representation of a field in the chart at `c`. -/
def fieldInChart (c : M) (V : ∀ x : M, TangentSpace I x) (y : E) : E :=
  let k := extChartAt I c
  mfderiv I I k (k.symm y) (V (k.symm y))

/-- The expression of a frame in a spatial chart, including its foot point. -/
def frameInChart (c : M) (v : FrameHom E M) : A :=
  (extChartAt I c v.1, (mfderiv I I (extChartAt I c) v.1).comp v.2)

/-- A local interpolation family in the chosen parameter and spatial charts. -/
def interpolationInCharts {h : IsOpen (frameSet E M)} (u : frameOpen h)
    (c : M) (Φ : frameOpen h × M → M) (a : A) (y : E) : E :=
  extChartAt I c (Φ ((extChartAt B u).symm a, (extChartAt I c).symm y))

/-- The normalized orbit secants determine one smooth global field, with
pointwise convergence of both the displacement and its spatial differential
in local coordinates. Its first jet differentiates the frame coordinates. -/
def secantFieldType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : _root_.GeoEleven.RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (h : IsOpen (frameSet E M)) (u : frameOpen h)
    (f : ℕ → isometryGroupValue g) (v : ℕ → frameOpen h) (w : (E × (E →L[ℝ] E))),
    (∀ i, (v i).val = spatialJet (f i).val u.val) →
    Tendsto v atTop (𝓝 u) →
    let κ := extChartAt (frameModel E) u
    let d := fun i => κ (v i) - κ u
    let a := fun i => ‖d i‖
    (∀ i, 0 < a i) →
    Tendsto (fun i => (a i)⁻¹ • d i) atTop (𝓝 w) →
    ∃ V : ∀ x : M, TangentSpace (𝓘(ℝ, E)) x,
      ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓘(ℝ, E)) M)) ∧
      (∀ (c x : M), x ∈ (extChartAt (𝓘(ℝ, E)) c).source →
        let k := extChartAt (𝓘(ℝ, E)) c
        let F := fun i y => k ((f i).val (k.symm y))
        Tendsto (fun i => (a i)⁻¹ • (F i (k x) - k x)) atTop
          (𝓝 (fieldInChart c V (k x))) ∧
        Tendsto (fun i => (a i)⁻¹ • (fderiv ℝ (F i) (k x) -
          ContinuousLinearMap.id ℝ E)) atTop (𝓝 (fderiv ℝ (fieldInChart c V) (k x)))) ∧
      (∀ (U : Set (frameOpen h)) (W : Set M) (Φ : frameOpen h × M → M),
        IsOpen U → u ∈ U → IsOpen W → IsInterpolation (g := g) u U W Φ →
        ∀ (c x : M), x ∈ W → x ∈ (extChartAt (𝓘(ℝ, E)) c).source →
          fieldInChart c V (extChartAt (𝓘(ℝ, E)) c x) =
            fderiv ℝ (fun b => interpolationInCharts u c Φ b (extChartAt (𝓘(ℝ, E)) c x)) (κ u) w) ∧
      (let p := u.val.1
       let k := extChartAt (𝓘(ℝ, E)) p
       let L : E →L[ℝ] E := (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) k p).comp u.val.2
       fderiv ℝ (fun b => frameInChart p (κ.symm b).val) (κ u) w =
         (fieldInChart p V (k p), (fderiv ℝ (fieldInChart p V) (k p)).comp L))

end
end Specs.GeoEleven.FrameSecantField
