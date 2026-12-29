import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.TangentialCommutator
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.HalfChartDensity

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
namespace FourVolumes.AN05.GraphSmoothing
open Tangential
variable {d m n : ℕ}

/-- Pass to time-first coordinates and extend by zero below the strip. -/
def entry (a : ℝ) (v : Field d m) (i : Fin m) (p : HalfChart.Chart d) : ℂ :=
  if -a < p.1 then v p.swap i else 0

def TraceFree (a : ℝ) (N : Set (Fin m)) (v : Field d m) : Prop :=
  ∀ i ∈ N, HalfChart.ZeroTrace (entry a v i)

def Supported (a b : ℝ) (K : Set (X d)) (v : Field d m) : Prop :=
  Localized a K v ∧ ∀ᵐ p ∂μ d a, p.2 < -b → v p = 0

def SmoothApprox (N : Set (Fin m)) (U : Set (Chart d)) (u : Field d m) : Prop :=
  ContDiff ℝ ∞ u ∧ (∀ i ∈ N, ∀ x, u (x,0) i = 0) ∧
    ∀ p : Chart d, p.2 ≤ 0 → p ∉ U → u p = 0

def applySystem (A : Mat m n) (B : Fin d → Coeff d m n) (c : Coeff d m n)
    (u : Field d m) : Field d n := fun p =>
  A (fderiv ℝ u p (0,1)) + (∑ i, B i p (fderiv ℝ u p (axis i,0))) + c p (u p)

def Expected.smoothing : Prop :=
  ∀ {d m n : ℕ} {a b : ℝ}, 0 < b → b < a →
  ∀ {K : Set (X d)}, IsCompact K →
  ∀ {U : Set (Chart d)}, IsOpen U → K ×ˢ Icc (-b) 0 ⊆ U → U ⊆ {p | -a < p.2} →
  ∀ {ρ : X d → ℝ}, Kernel ρ →
  ∀ (N : Set (Fin m)) (F : Fin d → Coeff d m m) (G : Fin d → Coeff d m n)
    (c : Coeff d m m) (e : Coeff d m n),
    (∀ i, SmoothNear a K (F i)) → (∀ i, SmoothNear a K (G i)) →
    BoundedZero a c → BoundedZero a e →
  ∀ {v w : Field d m} {y : Field d n}, Supported a b K v → TraceFree a N v →
    Graph a (ContinuousLinearMap.id ℝ _) F c v w → Graph a 0 G e v y →
    Vanishes a (fun ε => J ρ ε v - v) ∧
    Vanishes a (fun ε => output ρ F c v w ε - w) ∧
    Vanishes a (fun ε => output ρ G e v y ε - y) ∧
    (∀ᶠ ε in 𝓝[>] (0 : ℝ),
      let f := J ρ ε v
      Graph a (ContinuousLinearMap.id ℝ _) F c f (output ρ F c v w ε) ∧
      Graph a 0 G e f (output ρ G e v y ε) ∧ TraceFree a N f ∧
      ∃ D : Fin m → HalfChart.Chart d → HalfChart.Chart d → ℂ,
        (∀ i, HalfChart.HOne (entry a f i) (D i)) ∧
        ∃ u : ℕ → Field d m, (∀ j, SmoothApprox N U (u j)) ∧
          ∀ i, HalfChart.Converges (fun j p => u j p.swap i) (entry a f i) ∧
            ∀ r, HalfChart.Converges
              (fun j p => fderiv ℝ (fun z : HalfChart.Chart d => u j z.swap i) p r) (D i r)) ∧
    ∀ δ : ℝ≥0∞, 0 < δ → ∃ u : Field d m, SmoothApprox N U u ∧
      eLpNorm (u - v) 2 (μ d a) < δ ∧
      eLpNorm (applySystem (ContinuousLinearMap.id ℝ _) F c u - w) 2 (μ d a) < δ ∧
      eLpNorm (applySystem 0 G e u - y) 2 (μ d a) < δ

end FourVolumes.AN05.GraphSmoothing
