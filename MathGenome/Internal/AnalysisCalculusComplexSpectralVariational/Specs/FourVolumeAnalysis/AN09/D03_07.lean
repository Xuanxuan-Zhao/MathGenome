import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.ResolventRange

noncomputable section
namespace Specs.FourVolumeAnalysis.AN09
universe u

def EulerGridType := (ℕ → ℝ) → ℕ → Prop

/-- Only the prefix through N matters. Step i goes from i to i+1. -/
def EulerGrid (t : ℕ → ℝ) (N : ℕ) : Prop :=
  t 0 = 0 ∧ ∀ i < N, 0 < t (i+1) - t i

def eulerValueType := ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X],
  Set (X × X) → X → (ℕ → ℝ) → ℕ → X

def eulerValue {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : Set (X × X)) (x : X) (t : ℕ → ℝ) : ℕ → X :=
  Nat.rec x (fun i z => resolvent B (t (i+1) - t i) z)

def euler_incrementType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B : Set (X × X)}, MAccretive B → ∀ {x a : X}, (x,a) ∈ B →
    ∀ {t : ℕ → ℝ} {N : ℕ}, EulerGrid t N → ∀ i < N,
    ‖eulerValue B x t (i+1) - eulerValue B x t i‖ ≤ ‖a‖ * (t (i+1) - t i) ∧
    ∃ b, (eulerValue B x t (i+1), b) ∈ B ∧
      eulerValue B x t i = eulerValue B x t (i+1) + (t (i+1) - t i) • b ∧ ‖b‖ ≤ ‖a‖

def euler_comparisonType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B : Set (X × X)}, MAccretive B → ∀ {x a : X}, (x,a) ∈ B →
    ∀ {t s : ℕ → ℝ} {N M : ℕ}, EulerGrid t N → EulerGrid s M →
    ∀ i ≤ N, ∀ j ≤ M,
    ‖eulerValue B x t i - eulerValue B x s j‖ ≤ ‖a‖ * Real.sqrt
      ((t i - s j)^2 + (∑ p ∈ Finset.range i, (t (p+1) - t p)^2) +
        ∑ q ∈ Finset.range j, (s (q+1) - s q)^2)

end Specs.FourVolumeAnalysis.AN09
