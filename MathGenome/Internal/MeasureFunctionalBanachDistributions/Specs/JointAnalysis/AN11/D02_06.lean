import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.PowerLift
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.SharpLoss

noncomputable section
open MeasureTheory
open scoped ENNReal
open P102.Specs.U3 (WeakTempered Test)
open AN06.Fourier.Tempered (regularLp)
namespace Specs.JointAnalysis.AN11.D02_06
open Diagonal PowerModel WeightedBlocks TraceSeries

/-- The graph is single-valued and complex linear on its summation domain. -/
def graphType : Prop :=
  ∀ {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {φ : ℕ → Symbol (n+1)}
    {f g : WeakTempered (n+1)} {v w}, HasTrace φ f p v → HasTrace φ g p w →
    (f = g → v = w) ∧ HasTrace φ (f + g) p (v + w) ∧
    ∀ z : ℂ, HasTrace φ (z • f) p (z • v)

/-- The same sum works for all resolutions. True selects F, with target index p. -/
def boundedType : Prop :=
  ∀ {n : ℕ} {t : Bool} {a : Axis (n+1)} {γ s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)],
    besovRange a γ p q → (t = true → p < ∞) → sigma a γ p < s →
    ∀ {φ}, Admissible a φ → ∀ {ψ}, Admissible (tangentialAxis a) ψ →
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ f : WeakTempered (n+1),
      let M := size t (weight γ) s p q (blockFun φ f)
      M < ∞ → ∃ v, Absolute p (blockFun φ f) v ∧
        (∀ θ, Admissible a θ → HasTrace θ f p v) ∧
        bSize 1 (s - sigma a γ p) p (if t then p else q)
          (blockFun ψ (regularLp v)) ≤ C * M

/-- Every proposed improved bound fails already on Schwartz restrictions. -/
def optimalType : Prop :=
  ∀ {n : ℕ} {t : Bool} {a : Axis (n+1)} {γ s ε : ℝ} {p q : ℝ≥0∞},
    besovRange a γ p q → (t = true → p < ∞) → sigma a γ p < s → 0 < ε →
    ∀ {φ}, Admissible a φ → ∀ {ψ}, Admissible (tangentialAxis a) ψ →
    ∀ K : ℝ, 0 ≤ K → ∃ (f : Test (n+1)) (g : Test n), (∀ y, slice f y = g y) ∧
      let M := size t (weight γ) s p q (blockFun φ (f : WeakTempered (n+1)))
      M < ∞ ∧ ENNReal.ofReal K * M <
        bSize 1 (s - sigma a γ p + ε) p (if t then p else q)
          (blockFun ψ (g : WeakTempered n))

def hyperplaneType : Prop :=
  graphType ∧ schwartzType ∧ boundedType ∧ PowerLift.liftType ∧ optimalType

/-- The Schwartz inputs of the restriction graph lie in both trace domains. -/
def schwartzDomainsType : Prop :=
  ∀ {n : ℕ} {a : Axis (n+1)} {γ : ℝ} {p q : ℝ≥0∞},
    besovRange a γ p q → ∀ {φ}, Admissible a φ → ∀ (s : ℝ) (f : Test (n+1)),
    let u := AN06.Fourier.Tempered.regularFunction f.hasTemperateGrowth
    u ∈ Besov a φ (weight γ) s p q ∧
      (p < ∞ → u ∈ TriebelLizorkin a φ (weight γ) s p q)

end Specs.JointAnalysis.AN11.D02_06
