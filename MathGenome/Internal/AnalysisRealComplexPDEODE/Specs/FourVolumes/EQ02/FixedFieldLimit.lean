import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Caratheodory
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Data.EReal.Basic

open Set Filter Topology
namespace FourVolumes.EQ02.FixedFieldLimit
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def UniqueAt (U : Set (ℝ × E)) (f : ℝ → E → E) (s : ℝ) (z : E) : Prop :=
  ∀ I x K y, ACIVP U f I x s z → ACIVP U f K y s z → EqOn x y (I ∩ K)

def domain (U : Set (ℝ × E)) (f : ℝ → E → E) : Set (ℝ × ℝ × E) :=
  {p | ∃ K y, MaximalACSolution U f K y ∧ BasedAt K y p.2.1 p.2.2 ∧ p.1 ∈ K}

def convergenceType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {a b s : ℝ},
    LocalCaratheodory U f → IsOpen I → ACSolution U f I x → Icc a b ⊆ I →
    s ∈ Icc a b → UniqueAt U f s (x s) →
    ∀ (τ : ℕ → ℝ) (ξ : ℕ → E), Tendsto τ atTop (𝓝 s) → Tendsto ξ atTop (𝓝 (x s)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      (∃ K y, MaximalACSolution U f K y ∧ BasedAt K y (τ j) (ξ j)) ∧
      ∀ K y, MaximalACSolution U f K y → BasedAt K y (τ j) (ξ j) →
        Icc a b ⊆ K ∧ ∀ t ∈ Icc a b, dist (y t) (x t) < ε

def lifetimesType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E}, LocalCaratheodory U f →
    (∀ p ∈ U, UniqueAt U f p.1 p.2) →
    IsOpen (domain U f) ∧
    LowerSemicontinuousOn (fun p => ⨆ t : ℝ, ⨆ (_ : (t,p) ∈ domain U f), (t : EReal)) U ∧
    UpperSemicontinuousOn (fun p => ⨅ t : ℝ, ⨅ (_ : (t,p) ∈ domain U f), (t : EReal)) U

end FourVolumes.EQ02.FixedFieldLimit
