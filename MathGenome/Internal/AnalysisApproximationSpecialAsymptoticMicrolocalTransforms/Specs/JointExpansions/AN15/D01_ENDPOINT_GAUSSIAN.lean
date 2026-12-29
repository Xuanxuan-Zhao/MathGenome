import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.GaussianCrossing
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.GaussianFixedEndpoints
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.GaussianMinimumChart
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.GaussianLocalTransfer
import Mathlib.Topology.Order.LocalExtr

noncomputable section
open scoped ContDiff
open MeasureTheory Real Set Filter Topology Metric
namespace AN15.Gaussian

def UniformFormula.{u} : Prop := ErfcIdentity ∧ Division.{u} ∧ Expansion.{u}

def HalfMass : Prop := ∀ L : ℝ, 1 ≤ L →
  mass L 0 = (∫ t, weight L t) / 2 ∧ mass L 0 = √(2 * π / L) / 2

/-- Keep the exact boundary coefficient for a relative error on the mass scale.
Evaluating that coefficient at zero also gives a uniform two-term profile. -/
def CrossingProfile : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ N : ℕ, 1 ≤ N → ∀ f : ℝ → E, Regular (2*N) f → ∀ L σ : ℝ, 1 ≤ L →
  let β := σ / √L
  let m := √(π / (2 * L)) * erfc (σ / √2)
  mass L β = m ∧
  ‖tail L β f - (m • f 0 + (exp (-(σ^2)/2) * L⁻¹) • divided f β)‖ ≤
    supNorm (amplitude f 1) * L⁻¹ * m ∧
  ‖tail L β f - (m • f 0 + (exp (-(σ^2)/2) * L⁻¹) • deriv f 0)‖ ≤
    (√(2*π) + 1) * supNorm (amplitude f 1) / (L * √L)

def FixedEndpoints : Prop := NegativeMass ∧ PositiveMass ∧
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ N : ℕ, 1 ≤ N → ∀ f : ℝ → E, Regular (2*N) f →
  (∀ β : ℝ, β < 0 → ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
    ‖tail L β f - √(2 * π / L) • f 0‖ ≤ C / (L * √L)) ∧
  (∀ β : ℝ, 0 < β → ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
    ‖tail L β f - (weight L β / (L * β)) • f β‖ ≤ weight L β * (C / L^2))

def MassLower : Prop := ∀ B : ℝ, 0 ≤ B → ∃ c : ℝ, 0 < c ∧
  ∀ L β : ℝ, 1 ≤ L → β ≤ B →
    c * L⁻¹ * weight L (max β 0) ≤ mass L β

/-- The exterior amplitude may include the complementary cutoff. -/
def ExteriorEstimate : Prop :=
  ∀ B A δ : ℝ, 0 ≤ B → 0 ≤ A → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (D : Set ℝ) (p : ℝ → ℝ) (g : ℝ → E) (p₀ L β : ℝ),
  1 ≤ L → β ≤ B → MeasurableSet D → AEStronglyMeasurable p (volume.restrict D) →
  IntegrableOn g D → (∫ x in D, ‖g x‖) ≤ A →
  (∀ x ∈ D, g x ≠ 0 → p₀ + (max β 0)^2/2 + δ ≤ p x) →
  IntegrableOn (fun x => exp (-L * p x) • g x) D ∧
  ‖∫ x in D, exp (-L * p x) • g x‖ ≤
    C * exp (-L * δ/2) * exp (-L * p₀) * mass L β

/-- Finite Gaussian sum, before multiplication by the minimum's phase factor. -/
def gaussianSum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (N : ℕ) (f : ℝ → V) (L β : ℝ) :=
  mass L β • (∑ j ∈ Finset.range N, L⁻¹^j • amplitude f j 0) +
  weight L β • (∑ j ∈ Finset.range N, L⁻¹^(j+1) • divided (amplitude f j) β)

section
variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {p : ℝ × F → ℝ} {m : F → ℝ} {K : Set F}

def exteriorAmp (m : F → ℝ) (w : ℝ → ℝ) (a : F → ℝ → V) (s : F) (x : ℝ) :=
  (1 - localCut m w s x) • a s x

/-- The expansion for the portion in the chart needs no exterior hypotheses. -/
def LocalFormula (c : MinimumChart p m K) (w : ℝ → ℝ) (a : F → ℝ → V)
    (N : ℕ) (C : ℝ) (s : F) (b L : ℝ) : Prop :=
  let f := inverseAmp c w a s
  let β := c.t (b,s)
  let P := exp (-L * p (m s,s))
  IntegrableOn (fun x => (exp (-L * p (x,s)) * localCut m w s x) • a s x) (Ioi b) ∧
  localized p m w a s L b = P • tail L β f ∧
  ∃ e : V, ‖e‖ ≤ C * L⁻¹^N * mass L β ∧
    localized p m w a s L b = P • (gaussianSum N f L β + e)

/-- Both bounds use the same moving Gaussian mass, even for positive endpoints. -/
def FullFormula (c : MinimumChart p m K) (w : ℝ → ℝ) (a : F → ℝ → V)
    (N : ℕ) (δ D H : ℝ) (s : F) (b L : ℝ) : Prop :=
  let f := inverseAmp c w a s
  let β := c.t (b,s)
  let P := exp (-L * p (m s,s))
  let J := ∫ x in Ioi b, exp (-L * p (x,s)) • a s x
  let Jout := ∫ x in Ioi b, exp (-L * p (x,s)) • exteriorAmp m w a s x
  IntegrableOn (fun x => exp (-L * p (x,s)) • a s x) (Ioi b) ∧
  J = localized p m w a s L b + Jout ∧
  ‖Jout‖ ≤ D * exp (-L * δ/2) * P * mass L β ∧
  ∃ e : V, ‖e‖ ≤ H * L⁻¹^N * mass L β ∧ J = P • (gaussianSum N f L β + e)

end

/-- Endpoints may range freely in any common closed subinterval.
The cutoff and all error constants are chosen before the individual s, b and L. -/
def TransferOnChart.{u,v} {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ × F → ℝ} {m : F → ℝ} {K : Set F} (c : MinimumChart p m K) : Prop :=
  (∀ b : F → ℝ, ContinuousOn b K → (∀ s ∈ K, b s ∈ ball (m s) c.r) →
    ∃ R : ℝ, 0 ≤ R ∧ R < c.r ∧ ∀ s ∈ K, b s ∈ closedBall (m s) R) ∧
  ∀ {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
  ∀ R : ℝ, 0 ≤ R → R < c.r →
  ∃ (w : ℝ → ℝ) (ρ B : ℝ), R < ρ ∧ ρ < c.r ∧ ContDiff ℝ ∞ w ∧
    (∀ x, w x ∈ Icc (0 : ℝ) 1) ∧ tsupport w ⊆ ball (0 : ℝ) c.r ∧
    (∀ s, ContDiff ℝ ∞ (localCut m w s) ∧ tsupport (localCut m w s) ⊆ ball (m s) c.r ∧
      ∀ x ∈ ball (m s) ρ, localCut m w s x = 1) ∧
    (∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ s x, ‖iteratedDeriv k (localCut m w s) x‖ ≤ M) ∧
    0 ≤ B ∧ (∀ s ∈ K, ∀ b ∈ closedBall (m s) R, |c.t (b,s)| ≤ B) ∧
  ∀ N : ℕ, 1 ≤ N → ∀ a : F → ℝ → V,
    (∀ s ∈ K, ∀ x ∈ ball (m s) c.r, ContDiffAt ℝ (2*N : ℕ) (a s) x) →
    (∃ M : ℝ, ∀ s ∈ K, ∀ x ∈ ball (m s) c.r, ∀ k ≤ 2*N, ‖iteratedDeriv k (a s) x‖ ≤ M) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ K, Regular (2*N) (inverseAmp c w a s) ∧
      (∀ k ≤ 2*N, ∀ t, ‖iteratedDeriv k (inverseAmp c w a s) t‖ ≤ C) ∧
      ∀ b ∈ closedBall (m s) R, ∀ L : ℝ, 1 ≤ L → LocalFormula c w a N C s b L) ∧
    ∀ A δ : ℝ, 0 ≤ A → 0 < δ → ∃ D H : ℝ, 0 ≤ D ∧ 0 ≤ H ∧
      ∀ s ∈ K, ∀ b ∈ closedBall (m s) R,
      let g := exteriorAmp m w a s
      let β := c.t (b,s)
      AEStronglyMeasurable (fun x => p (x,s)) (volume.restrict (Ioi b)) →
      IntegrableOn g (Ioi b) → (∫ x in Ioi b, ‖g x‖) ≤ A →
      (∀ x ∈ Ioi b, g x ≠ 0 → p (m s,s) + (max β 0)^2/2 + δ ≤ p (x,s)) →
      ∀ L : ℝ, 1 ≤ L → FullFormula c w a N δ D H s b L

def AnalyticSliceMeasurable : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ × F → ℝ} {b : ℝ} {s : F},
    (∀ x ∈ Ioi b, AnalyticAt ℝ p (x,s)) →
      AEStronglyMeasurable (fun x => p (x,s)) (volume.restrict (Ioi b))

def ChartApplication.{u,v} : Prop :=
  ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ × F → ℝ} {m : F → ℝ} {K : Set F} (c : MinimumChart p m K),
    IsCompact K → (∀ s ∈ K, AnalyticAt ℝ m s) → TransferOnChart.{u,v} c

/-- Choose a common chart as small as needed for the local amplitude estimates. -/
def AnalyticTransfer.{u,v} : Prop :=
  ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (p : ℝ × F → ℝ) (m : F → ℝ) (K : Set F), IsCompact K →
    (∀ s ∈ K, AnalyticAt ℝ m s) →
    (∀ s ∈ K, AnalyticAt ℝ p (m s,s)) →
    (∀ s ∈ K, ∀ᶠ a in 𝓝 s, IsLocalMin (fun x => p (x,a)) (m a)) →
    (∀ s ∈ K, 0 < deriv (deriv (fun x => p (x,s))) (m s)) →
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ c : MinimumChart p m K, c.r = r ∧ TransferOnChart.{u,v} c

end AN15.Gaussian
