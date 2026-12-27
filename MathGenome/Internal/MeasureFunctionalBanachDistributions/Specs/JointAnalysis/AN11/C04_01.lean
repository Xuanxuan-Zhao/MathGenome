import MathGenome.Internal.FourierSobolev.Specs.P102.U4.ZeroExtension

/-! AN11-C04-01. The zeroth coordinate identifies the closed graph with
the distribution-defined classes. The topology for the test closure is
the graph norm topology, also for infinite exponent. -/
noncomputable section
open Set TopologicalSpace MeasureTheory P102.U4
open scoped Distributions ENNReal
namespace JointAnalysis.AN11.Expected

def SobolevType := {d : ℕ} → (𝕜 : Type) → [RCLike 𝕜] → (Ω : Opens (Space d)) →
  (m : ℕ) → (p : ℝ≥0∞) → [Fact (1 ≤ p)] → Type

def SobolevValue : SobolevType := @P102.U4.Sobolev
def SobolevZeroValue : SobolevType := @P102.U4.SobolevZero

def TupleImage : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Opens (Space d))
    (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)],
    Set.range (fun u : Sobolev 𝕜 Ω m p => u.val) =
      {v : SobolevTuple 𝕜 Ω m p | ∀ (α : SobolevIndex d m) (φ : TestSpace 𝕜 Ω),
        (∫ x in Ω, v α x * φ x) = (-1 : 𝕜) ^ α.val.card *
          ∫ x in Ω, v (zeroSobolevIndex d m) x * multiPartial φ α.val x}

def ClosedImage : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Opens (Space d))
    (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)],
    IsClosed (Set.range (fun u : Sobolev 𝕜 Ω m p => u.val))

def DerivativeDistribution : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Opens (Space d))
    (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : Sobolev 𝕜 Ω m p) (α : SobolevIndex d m),
    distributionPartial α.val (regularDistribution Ω (sobolevUnderlying u)) =
      regularDistribution Ω (sobolevDerivative u α)

def DerivativeUnique : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Opens (Space d))
    (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : Sobolev 𝕜 Ω m p) (α : SobolevIndex d m) (v : DomainLp 𝕜 Ω p),
    distributionPartial α.val (regularDistribution Ω (sobolevUnderlying u)) =
      regularDistribution Ω v → v = sobolevDerivative u α

def UnderlyingInjective : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Opens (Space d))
    (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)],
    Function.Injective (@sobolevUnderlying d 𝕜 _ Ω m p _)

def UnderlyingRange : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Opens (Space d))
    (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)],
    Set.range (@sobolevUnderlying d 𝕜 _ Ω m p _) =
      {u | HasSobolevDerivatives Ω m p u}

def SumNorm : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Opens (Space d))
    (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Sobolev 𝕜 Ω m p),
    ‖u‖ = ∑ α : SobolevIndex d m, ‖sobolevDerivative u α‖

def Banach : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Opens (Space d))
    (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)],
    CompleteSpace (Sobolev 𝕜 Ω m p)

def SmoothInclusion : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Opens (Space d)) (m : ℕ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : TestSpace 𝕜 Ω),
    ∃ u : Sobolev 𝕜 Ω m p, sobolevUnderlying u = testToDomainLp Ω p φ

def Closure : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Opens (Space d)) (m : ℕ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)],
    (sobolevZeroSubmodule 𝕜 Ω m p : Set (Sobolev 𝕜 Ω m p)) =
      closure {u | ∃ φ : TestSpace 𝕜 Ω, sobolevUnderlying u = testToDomainLp Ω p φ}

end JointAnalysis.AN11.Expected
