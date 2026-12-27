import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C06_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.LipschitzDomains
import MathGenome.Internal.FourierSobolev.Specs.P102.Trace.BoundaryFractionalSpace

noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal ContDiff
open P102.Fractional (Domain geometryCoordinates)
open P102.Trace.BoundaryFractional (Atlas localizedPullback)
open Specs.FourierAN06.Scales (InhomogeneousResolution inhomogeneousBesovNorm)

namespace JointAnalysis.AN11.Boundary

variable {n : ℕ}

def flatPoint (x : Domain n) : Domain (n+1) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ : Fin (n+1) => ℝ) x.ofLp 0)

abbrev FlatLp (n : ℕ) (p : ℝ≥0∞) := Lp ℂ p (volume : Measure (Domain n))

abbrev SurfaceLp (G : Set (Domain (n+1))) (p : ℝ≥0∞) :=
  Lp ℂ p (surfaceMeasure G)

/-- An atlas always has Lipschitz graph functions, with smoothness on the
open bases required from order one onwards. The cutoffs are ambient smooth
and supported in strictly smaller cylinders. -/
def AdmissibleAtlas (G : Set (Domain (n+1))) (s : ℝ) :=
  {A : Atlas (geometryCoordinates n ⁻¹' G) //
    0 < s ∧ (1 ≤ s → ∀ i, ContDiffOn ℝ ∞ (A.chart i).graphFunction
      (ball (A.chart i).center (A.chart i).radius))}

variable {G : Set (Domain (n+1))} {s : ℝ} {p : ℝ≥0∞}

def localPiece (A : AdmissibleAtlas G s) (i : Fin A.val.count)
    (g : SurfaceLp G p) : Domain n → ℂ :=
  localizedPullback A.val i (fun z => g (geometryCoordinates n z))

variable [Fact (1 ≤ p)]

def flatBesovNorm (r : InhomogeneousResolution n) (s : ℝ) (g : FlatLp n p) : ℝ≥0∞ :=
  inhomogeneousBesovNorm r s p p (MeasureTheory.Lp.toTemperedDistribution g)

def flatBesov (r : InhomogeneousResolution n) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Set (FlatLp n p) :=
  {g | flatBesovNorm r s g < ⊤}

/-- The extended norm keeps failure of local Lp membership visible. -/
def surfaceBesovNorm (r : InhomogeneousResolution n) (A : AdmissibleAtlas G s)
    (g : SurfaceLp G p) : ℝ≥0∞ := by
  classical
  exact ∑ i : Fin A.val.count,
    if h : MemLp (localPiece A i g) p volume then
      flatBesovNorm r s (h.toLp (localPiece A i g))
    else ⊤

def surfaceBesov (r : InhomogeneousResolution n) (A : AdmissibleAtlas G s)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : Set (SurfaceLp G p) :=
  {g | surfaceBesovNorm r A g < ⊤}

/-- Closure in the input Sobolev norm and the boundary Lp norm.
The input projection records a.e. equality on the open set. -/
def traceGraph {d : ℕ} {B : Type} [MeasurableSpace B] {X : Type}
    [TopologicalSpace X] (U : Set (Domain d)) (underlying : X → Domain d → ℂ)
    (μ : Measure B) (point : B → Domain d) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Set (X × Lp ℂ p μ) :=
  closure {z | ∃ f : Domain d → ℂ, ContDiff ℝ ∞ f ∧
    underlying z.1 =ᵐ[volume.restrict U] f ∧
    (⇑z.2) =ᵐ[μ] (f ∘ point)}

def flatTraceGraph (n m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Set (P102.U4.Sobolev ℂ (P102.Trace.halfSpace n) m p × FlatLp n p) :=
  traceGraph (H n) (fun u => ⇑(P102.U4.sobolevUnderlying u)) volume flatPoint p

def surfaceTraceGraph (U : TopologicalSpace.Opens (Domain (n+1))) (m : ℕ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Set (P102.U4.Sobolev ℂ U m p × SurfaceLp (U : Set (Domain (n+1))) p) :=
  traceGraph (U : Set (Domain (n+1))) (fun u => ⇑(P102.U4.sobolevUnderlying u))
    (surfaceMeasure (U : Set (Domain (n+1)))) id p

def flatFractionalTraceGraph (n : ℕ) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Set (P102.Fractional.Space ℂ (H n) s p × FlatLp n p) :=
  traceGraph (H n) (fun u => ⇑(P102.Fractional.firstProjection u)) volume flatPoint p

def surfaceFractionalTraceGraph (G : Set (Domain (n+1))) (s : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    Set (P102.Fractional.Space ℂ G s p × SurfaceLp G p) :=
  traceGraph G (fun u => ⇑(P102.Fractional.firstProjection u)) (surfaceMeasure G) id p

/-- An operator realizes the ordinary graph continuously. For a stronger
target norm N (e.g. the Besov norm), the range estimate is separate. -/
def IsContinuousTrace {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (graph : Set (X × Y)) (T : X → Y) : Prop :=
  Continuous T ∧ ∀ u g, (u, g) ∈ graph ↔ T u = g

namespace Expected
abbrev flatPointType := type_of% (@JointAnalysis.AN11.Boundary.flatPoint)
abbrev FlatLpType := type_of% (@JointAnalysis.AN11.Boundary.FlatLp)
abbrev SurfaceLpType := type_of% (@JointAnalysis.AN11.Boundary.SurfaceLp)
abbrev AdmissibleAtlasType := type_of% (@JointAnalysis.AN11.Boundary.AdmissibleAtlas)
abbrev localPieceType := type_of% (@JointAnalysis.AN11.Boundary.localPiece)
abbrev flatBesovNormType := type_of% (@JointAnalysis.AN11.Boundary.flatBesovNorm)
abbrev flatBesovType := type_of% (@JointAnalysis.AN11.Boundary.flatBesov)
abbrev surfaceBesovNormType := type_of% (@JointAnalysis.AN11.Boundary.surfaceBesovNorm)
abbrev surfaceBesovType := type_of% (@JointAnalysis.AN11.Boundary.surfaceBesov)
abbrev traceGraphType := type_of% (@JointAnalysis.AN11.Boundary.traceGraph)
abbrev flatTraceGraphType := type_of% (@JointAnalysis.AN11.Boundary.flatTraceGraph)
abbrev surfaceTraceGraphType := type_of% (@JointAnalysis.AN11.Boundary.surfaceTraceGraph)
abbrev flatFractionalTraceGraphType := type_of% (@JointAnalysis.AN11.Boundary.flatFractionalTraceGraph)
abbrev surfaceFractionalTraceGraphType := type_of% (@JointAnalysis.AN11.Boundary.surfaceFractionalTraceGraph)
abbrev IsContinuousTraceType := type_of% (@JointAnalysis.AN11.Boundary.IsContinuousTrace)
end Expected
end JointAnalysis.AN11.Boundary
