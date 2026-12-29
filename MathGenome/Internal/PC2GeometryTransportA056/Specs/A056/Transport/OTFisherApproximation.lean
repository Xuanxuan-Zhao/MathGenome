import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWeightedLimit
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTGibbsEntropy
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C04_02

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace A056.OT.Spec

def fisherApproximation : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {K : ℝ}, 0 < K → ∀ {V : E d → ℝ}, ∀ hV : ContDiff ℝ 1 V,
    ConvexOn ℝ Set.univ (fun x => V x - K / 2 * ‖x‖ ^ 2) →
    (∃ C : ℝ, ∀ x, ‖gradient V x‖ ≤ C * (1 + ‖x‖)) →
    ∀ (h₀ : 0 < gibbsMass V) (hf : gibbsMass V < ⊤),
    let γ := gibbsLaw V h₀ hf
    let m : Measure (E d) := γ
    ∀ (g : E d → ℝ) (G : E d → E d), WeakGradientL2Loc g G →
    (∫ x, g x ^ 2 ∂m) = 1 → MemLp G 2 m →
    ∀ u : ℕ → E d → ℝ, (∀ n, ContDiff ℝ ∞ (u n) ∧ HasCompactSupport (u n)) →
    Tendsto (fun n => eLpNorm (u n - g) 2 m) atTop (𝓝 0) →
    Tendsto (fun n => eLpNorm (gradient (u n) - G) 2 m) atTop (𝓝 0) →
    ∃ (ε : ℕ → ℝ) (μ : Pp (E d) 2 (by norm_num))
      (ν : ℕ → Pp (E d) 2 (by norm_num)) (ρ : ℕ → E d → ℝ),
    let c := fun n => ∫ x, u n x ^ 2 + ε n ∂m
    (∀ n, 0 < ε n) ∧ StrictAnti ε ∧ Tendsto ε atTop (𝓝 0) ∧
    μ.law.toMeasure = m.withDensity (fun x => ENNReal.ofReal (g x ^ 2)) ∧
    Tendsto c atTop (𝓝 1) ∧
    (∀ n, 0 < c n ∧
      (ν n).law.toMeasure = m.withDensity (fun x =>
        ENNReal.ofReal ((u n x ^ 2 + ε n) / c n)) ∧
      (⊥ < entropy (ν n).law ∧ entropy (ν n).law < ⊤) ∧
      (0 ≤ relativeEntropy (ν n).law γ ∧ relativeEntropy (ν n).law γ < ⊤) ∧
      (∃ C : ℝ, ∀ x, ‖gradient (fun y => Real.log (ρ n y)) x‖ ≤ C * (1 + ‖x‖)) ∧
      MemLp (gradient V) 2 (ν n).law.toMeasure ∧
      ∃ hρ : PositiveC1Density (ν n).law (ρ n),
      ∃ hI : relativeFisher V (ν n).law (ρ n) hV hρ < ⊤,
        relativeFisherReal V (ν n).law (ρ n) hV hρ hI ≤
          4 / c n * ∫ x, ‖gradient (u n) x‖ ^ 2 ∂m) ∧
    Tendsto (fun n => ∫ x, |u n x ^ 2 - g x ^ 2| ∂m) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, ‖x‖ ^ 2 ∂(ν n).law.toMeasure) atTop
      (𝓝 (∫ x, ‖x‖ ^ 2 ∂μ.law.toMeasure)) ∧
    Tendsto (fun n => Wp (ν n) μ) atTop (𝓝 0)

end A056.OT.Spec
