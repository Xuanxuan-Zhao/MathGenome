import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ChartData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.GermChains

open Set Filter Topology
namespace JointExpansions.AN14.Painleve.ChartRow

def AtOrdinary (r : ChartRow) (p : Parameters) (γ : ℝ → ℂ)
    (G : ℝ → ℂ → ℂ) (t : ℝ) (y : ℂ → ℂ) : Prop :=
  RegularAt r.energy.equation p (γ t) y ∧ y =ᶠ[𝓝[≠] (γ t)] G t

/-- Only ordinary occurrences are needed to test approach. -/
def Approaches (r : ChartRow) (p : Parameters) (γ : ℝ → ℂ)
    (G : ℝ → ℂ → ℂ) (b : ℝ) : Prop :=
  ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ t in 𝓝[<] b, ∀ y, r.AtOrdinary p γ G t y →
    ∃ w ∈ U, w ≠ (0 : ℂ) ∧ y (γ t) = match r.value with
      | none => w⁻¹
      | some c => c + w

def EnergyBound (r : ChartRow) (p : Parameters) (γ : ℝ → ℂ)
    (G : ℝ → ℂ → ℂ) (b : ℝ) : Prop :=
  ∃ B : ℝ, ∀ᶠ t in 𝓝[<] b, ∀ y, r.AtOrdinary p γ G t y →
    r.energy.regular (γ t) (y (γ t)) →
    ‖r.energy.E p (γ t) (y (γ t)) (deriv y (γ t))‖ ≤ B

def Lift (r : ChartRow) (x y u : ℂ) : Prop :=
  r.regular x u ∧ r.Y x u = y ∧
  ∃ g : ℂ × ℂ → ℂ, AnalyticAt ℂ g (x,y) ∧ g (x,y) = u ∧
    ∀ᶠ z in 𝓝 (x,y), r.regular z.1 (g z) ∧ r.Y z.1 (g z) = z.2

def Spec.compactness : Prop :=
  ∀ (r : ChartRow) (p : Parameters) (l b : ℝ) (a : ℂ)
    (γ : ℝ → ℂ) (G : ℝ → ℂ → ℂ),
    l < b → a ∈ base r.energy.equation →
    GermChain (fun y x => MeromorphicSolutionAt r.energy.equation p x y) (Ioo l b) γ G →
    Tendsto γ (𝓝[<] b) (𝓝 a) → ¬ (∀ᶠ t in 𝓝[<] b, γ t = a) →
    r.Approaches p γ G b → r.EnergyBound p γ G b →
    r.energyAt p a → r.liftingAt a →
    ∃ (s v₀ : ℂ) (t : ℕ → ℝ) (u v : ℕ → ℂ) (y : ℕ → ℂ → ℂ),
      r.sign p s ∧ Tendsto t atTop (𝓝[<] b) ∧ Tendsto u atTop (𝓝 0) ∧
      Tendsto v atTop (𝓝 v₀) ∧ ∀ n, t n ∈ Ioo l b ∧ r.AtOrdinary p γ G (t n) (y n) ∧
        r.Lift (γ (t n)) (y n (γ (t n))) (u n) ∧
        r.Z (γ (t n)) (u n) (r.velocity p s (γ (t n)) (u n) (v n)) =
          deriv (y n) (γ (t n))

end JointExpansions.AN14.Painleve.ChartRow
