import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApApproximation
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApSmoothCutoffs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApSmoothDensity

/-! Approximation in Appendix A of the adopted source, including completed Lebesgue
measure and completed measures given by positive smooth chart densities. -/

open Filter Set MeasureTheory
open scoped ContDiff ENNReal Manifold Topology
open Specs.OrdinaryV89.ApBoxOuter
open Specs.OrdinaryV89.ApSmoothCutoffs (flatExp transition boxCutoff)
open Specs.OrdinaryV89.ApSmoothDensity (chartVolume HasSmoothChartDensity)

namespace Specs.ShiftLimits.Classical.Density

def ClosedIndicatorApproximation : Prop :=
  ∀ {X : Type*} [MetricSpace X] (F : Set X), IsClosed F → F.Nonempty →
    (∀ m : ℕ, Continuous fun x : X => max 0 (1 - (m : ℝ) * Metric.infDist x F)) ∧
      ∀ x : X, Tendsto (fun m : ℕ => max 0 (1 - (m : ℝ) * Metric.infDist x F)) atTop
        (𝓝 (F.indicator (fun _ => (1 : ℝ)) x))

def ContinuousLpDensity : Prop :=
  ∀ {X 𝕜 : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [RCLike 𝕜] (μ : Measure X) [IsFiniteMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
    DenseRange (ContinuousMap.toLp p μ ℝ : C(X, 𝕜) →L[ℝ] Lp 𝕜 p μ)

def CylindersGenerateBorel : Prop :=
  ∀ {ι : Type*} [Countable ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, CompactSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)],
    MeasurableSpace.generateFrom (squareCylinders fun i => {s : Set (X i) | MeasurableSet s}) =
      borel (∀ i, X i)

def CylinderLpDensity : Prop :=
  ∀ {ι 𝕜 : Type*} [Countable ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, CompactSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [RCLike 𝕜] (μ : Measure (∀ i, X i)) [IsFiniteMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)],
    p ≠ ⊤ → Dense {u : Lp 𝕜 p μ | ∃ (s : Finset ι) (g : C((∀ i : s, X i), 𝕜)),
      ContinuousMap.toLp p μ ℝ
        (g.comp (⟨s.restrict, continuous_pi fun i => continuous_apply (i : ι)⟩ :
          C((∀ i, X i), (∀ i : s, X i)))) = u}

/-- Function-level form for any countable coordinate type, including a subtype
of selected coordinates. The approximants are bounded on the finite subproduct. -/
def BoundedCylinderApproximation : Prop :=
  ∀ {ι 𝕜 : Type*} [Countable ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, CompactSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [RCLike 𝕜] (μ : Measure (∀ i, X i)) [IsFiniteMeasure μ] {p : ℝ≥0∞},
    1 ≤ p → p ≠ ⊤ → ∀ {f : (∀ i, X i) → 𝕜}, MemLp f p μ →
    ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ (s : Finset ι) (g : C((∀ i : s, X i), 𝕜)),
      (∃ B : ℝ, ∀ y, ‖g y‖ ≤ B) ∧
      MemLp (fun x => g (s.restrict x)) p μ ∧
      eLpNorm (f - fun x => g (s.restrict x)) p μ < ε

/-- Here `flatExp t` is `exp (-1 / t)` for `t > 0`, and zero otherwise. -/
def FlatExpSmoothAndFlat : Prop :=
  ContDiff ℝ ∞ flatExp ∧ ∀ n : ℕ, iteratedDeriv n flatExp 0 = 0

/-- The transition is `flatExp t / (flatExp t + flatExp (1 - t))`. -/
def TransitionProperties : Prop :=
  ContDiff ℝ ∞ transition ∧ (∀ t, transition t ∈ Icc 0 1) ∧
    (∀ t ≤ 0, transition t = 0) ∧ (∀ t ≥ 1, transition t = 1)

/-- Products of outward transitions on bounded half-open coordinate boxes. -/
def BoxCutoffProperties : Prop :=
  ∀ {d : ℕ} (B : Box d) {δ : ℝ}, 0 < δ →
    ContDiff ℝ ∞ (boxCutoff B δ) ∧ HasCompactSupport (boxCutoff B δ) ∧
    (∀ x, boxCutoff B δ x ∈ Icc 0 1) ∧ EqOn (boxCutoff B δ) 1 (boxSet B)

def BoxCutoffApproximation : Prop :=
  ∀ {d : ℕ} (B : Box d) {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ →
    ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ δ > 0,
      eLpNorm (boxCutoff B δ - (boxSet B).indicator (fun _ => (1 : ℝ))) p
        (completedVolume d) < ε

def SmoothDenseOnOpen : Prop :=
  ∀ {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Coordinates d)}, IsOpen U →
    ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ →
    ∀ {f : Coordinates d → F}, MemLp f p ((completedVolume d).restrict U) →
    ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ g : Coordinates d → F,
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
        MemLp g p ((completedVolume d).restrict U) ∧
        eLpNorm (f - g) p ((completedVolume d).restrict U) < ε

def DensityBounds : Prop :=
  ∀ {d : ℕ} {U K : Set (Coordinates d)} {ρ : Coordinates d → ℝ},
    ContinuousOn ρ U → (∀ x ∈ U, 0 < ρ x) → IsCompact K → K ⊆ U →
    ∃ a b : ℝ, 0 < a ∧ ∀ x ∈ K, a ≤ ρ x ∧ ρ x ≤ b

def WeightedChartDensity : Prop :=
  ∀ {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Coordinates d)}, IsOpen U → ∀ {ρ : Coordinates d → ℝ},
    ContDiffOn ℝ ∞ ρ U → (∀ x ∈ U, 0 < ρ x) →
    ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ →
    ∀ {f : U → F}, MemLp f p (chartVolume U ρ).completion →
    ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ g : Coordinates d → F,
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
        MemLp (fun x : U => g x) p (chartVolume U ρ).completion ∧
        eLpNorm (f - fun x : U => g x) p (chartVolume U ρ).completion < ε

/-- The chart measure is the pushforward of the restricted measure, and the
chart cover is countable with relatively compact domains. -/
def ManifoldDensity : Prop :=
  ∀ {d : ℕ} {M F : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates d) M] [IsManifold 𝓘(ℝ, Coordinates d) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure M), HasSmoothChartDensity (d := d) μ →
    ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ →
    ∀ {f : M → F}, MemLp f p μ.completion →
    ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ g : M → F,
      ContMDiff 𝓘(ℝ, Coordinates d) 𝓘(ℝ, F) ∞ g ∧ HasCompactSupport g ∧
        MemLp g p μ.completion ∧ eLpNorm (f - g) p μ.completion < ε

/-- Pointwise chart hypotheses on a second-countable smooth manifold suffice. -/
def LocalManifoldDensity : Prop :=
  ∀ {d : ℕ} {M F : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Coordinates d) M] [IsManifold 𝓘(ℝ, Coordinates d) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure M),
    (∀ x : M, ∃ e : OpenPartialHomeomorph M (Coordinates d), x ∈ e.source ∧
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coordinates d) ∞ M ∧
      ∃ ρ : Coordinates d → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧
        (∀ y ∈ e.target, 0 < ρ y) ∧
        Measure.map e.toHomeomorphSourceTarget
          (μ.comap (Subtype.val : e.source → M)) = chartVolume e.target ρ) →
    ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ →
    ∀ {f : M → F}, MemLp f p μ.completion →
    ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ g : M → F,
      ContMDiff 𝓘(ℝ, Coordinates d) 𝓘(ℝ, F) ∞ g ∧ HasCompactSupport g ∧
        MemLp g p μ.completion ∧ eLpNorm (f - g) p μ.completion < ε

end Specs.ShiftLimits.Classical.Density
