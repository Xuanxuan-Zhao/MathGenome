import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.FixedFieldLimit
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.VaryingLimit

open Set Filter Topology
namespace FourVolumes.EQ02.D02_07
open FixedFieldLimit StartControl VaryingLimit
universe u

/-- The speed and Lipschitz hypotheses can use separate local cylinders.
A single cylinder with both bounds supplies both hypotheses directly. -/
def changingFieldsType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {a b s : ℝ}
    {U : ℕ → Set (ℝ × E)} {g : ℕ → ℝ → E → E},
    IsOpen I → ACSolution V f I x → Icc a b ⊆ I → s ∈ Icc a b →
    (∀ j, LocalCaratheodory (U j) (g j)) → CommonSpeed U g (Icc a b) x →
    LocalRates g (Icc a b) x → Residual g f (Icc a b) x →
    ∀ (τ : ℕ → ℝ) (ξ : ℕ → E), Tendsto τ atTop (𝓝 s) → Tendsto ξ atTop (𝓝 (x s)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      (∃ K y, MaximalACSolution (U j) (g j) K y ∧ BasedAt K y (τ j) (ξ j)) ∧
      ∀ K y, MaximalACSolution (U j) (g j) K y → BasedAt K y (τ j) (ξ j) →
        Icc a b ⊆ K ∧ ∀ t ∈ Icc a b, dist (y t) (x t) < ε

def changingStartAndFieldType : Prop :=
  convergenceType.{u} ∧ changingFieldsType.{u} ∧ lifetimesType.{u}

end FourVolumes.EQ02.D02_07
