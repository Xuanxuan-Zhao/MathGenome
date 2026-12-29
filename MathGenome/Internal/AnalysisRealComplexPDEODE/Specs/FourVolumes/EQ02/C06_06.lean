import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.OrderForward

open Set
namespace FourVolumes.EQ02.C06_06Spec
local notation "V" n:max => EuclideanSpace ℝ (Fin n)

def comparison : Prop := OrderForwardSpec.strictForward ∧ OrderForwardSpec.weakForward

/-- It suffices to have some ordered local solution pair for each ordered
initial pair, whenever the starting time admits a right interval. -/
def necessity : Prop :=
  ∀ {n : ℕ} {T : Set ℝ} {U : Set (ℝ × V n)} {f : ℝ → V n → V n},
    BarrierField T U f →
    (∀ s, (∃ b ∈ T, s < b) → ∀ y z, (s,y) ∈ U → (s,z) ∈ U → ComponentLE y z →
      ∃ a : ℝ, s < a ∧ ∃ u v : ℝ → V n,
        ClassicalIVP U f (Icc s a) u s y ∧ ClassicalIVP U f (Icc s a) v s z ∧
        ∀ r ∈ Icc s a, ComponentLE (u r) (v r)) →
    QuasimonotoneField U f

/-- Spatial differentiability suffices on the open convex time slices. -/
def partials : Prop :=
  ∀ {n : ℕ} {T : Set ℝ} {U : Set (ℝ × V n)} {f : ℝ → V n → V n},
    BarrierField T U f →
    (∀ t ∈ T, Convex ℝ {x | (t,x) ∈ U}) →
    (∀ t x, (t,x) ∈ U → DifferentiableAt ℝ (f t) x) →
    (QuasimonotoneField U f ↔
      ∀ t x, (t,x) ∈ U → ∀ i j : Fin n, j ≠ i →
        0 ≤ fderiv ℝ (f t) x (EuclideanSpace.single j 1) i)

end FourVolumes.EQ02.C06_06Spec
