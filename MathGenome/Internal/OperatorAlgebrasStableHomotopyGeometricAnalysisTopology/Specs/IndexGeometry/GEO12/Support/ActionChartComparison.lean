import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ReducedLength
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MetricTransport
noncomputable section
open scoped Manifold Topology
open MeasureTheory Filter Set
namespace IndexGeometry.GEO12.ChartComparison
open Geometry RicciFlow ReducedLength
variable {M : Manifold}

def VelocityLaw (M : Manifold) : Prop :=
  ∀ {c : ℝ → M} {J : Set ℝ} {a : M} {r : ℝ},
    J ∈ 𝓝 r → ContinuousOn c J → c r ∈ (extChartAt M.model a).source →
    components a (c r) (velocity c J r) = deriv (extChartAt M.model a ∘ c) r

def QuadLaw (M : Manifold) : Prop :=
  ∀ (k : RiemannianMetric M) {a y : M}, y ∈ (extChartAt M.model a).source →
    ∀ v : Tangent M y, let w := ∑ i, components a y v i • coordField a i y
                       k.g y w w = k.g y v v

def density (g : ℝ → RiemannianMetric M) (t₀ : ℝ) (I : Set ℝ) (c : ℝ → M) (s : ℝ) :=
  speedSq (g (t₀ - s^2)) c I s / 2 + 2*s^2*scalar (g (t₀ - s^2)) (c s)

def localDensity (G : ℝ × Model M → Matrix (Fin M.dim) (Fin M.dim) ℝ)
    (U : ℝ × Model M → ℝ) (d : ℝ → Model M) (s : ℝ) :=
  (∑ i, ∑ j, G (s,d s) i j * deriv d s i * deriv d s j)/2 + U (s,d s)

def comparisonType : Prop :=
  ∀ {M : Manifold}, VelocityLaw M → QuadLaw M →
  ∀ (g : ℝ → RiemannianMetric M) (T t₀ : ℝ) (p : M) (t : ℝ) (x : M),
  Closed M → IsFlow g (Ico 0 T) → RegularDomain T t₀ p t x →
  let b := Real.sqrt (t₀-t)
  let I := Icc 0 b
  ∀ c : ℝ → M, c 0 = p → c b = x → CurveAC c I → IntegrableOn (speedSq (g t₀) c I) I →
  IntegrableOn (density g t₀ I c) I →
  (∀ f : ℝ → M, f 0 = p → f b = x → CurveAC f I → IntegrableOn (speedSq (g t₀) f I) I →
    (∫ s in I, density g t₀ I c s) ≤ ∫ s in I, density g t₀ I f s) →
  ∀ (l r : ℝ), l < r →
  let J := Icc l r
  J ⊆ I → ∀ (a : M) (O : Set (Model M)),
  let e := extChartAt M.model a
  let q := e ∘ c
  IsOpen O → O ⊆ e.target → MapsTo c J e.source → MapsTo q J O →
  MemLp (deriv q) 2 (volume.restrict J) →
  ∀ (G : ℝ × Model M → Matrix (Fin M.dim) (Fin M.dim) ℝ) (U : ℝ × Model M → ℝ),
  (∀ i j, ContinuousOn (fun z => G z i j) (J ×ˢ O)) → ContinuousOn U (J ×ˢ O) →
  (∀ s ∈ J, ∀ y ∈ O, ∀ i j, G (s,y) i j =
    (g (t₀-s^2)).g (e.symm y) (coordField a i (e.symm y)) (coordField a j (e.symm y))) →
  (∀ s ∈ J, ∀ y ∈ O, U (s,y) = 2*s^2*scalar (g (t₀-s^2)) (e.symm y)) →
  ∀ d : ℝ → Model M, AbsolutelyContinuousOnInterval d l r → MapsTo d J O →
  d l = q l → d r = q r → MemLp (deriv d) 2 (volume.restrict J) →
  (∫ s in J, localDensity (M := M) G U q s) ≤ ∫ s in J, localDensity (M := M) G U d s
end IndexGeometry.GEO12.ChartComparison
