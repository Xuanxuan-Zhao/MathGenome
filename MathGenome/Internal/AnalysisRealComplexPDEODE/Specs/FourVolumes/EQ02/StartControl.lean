import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Caratheodory

open Set Filter MeasureTheory Metric
open scoped Topology
namespace FourVolumes.EQ02.StartControl
universe u

def CommonSpeed {E : Type u} [NormedAddCommGroup E]
    (U : ℕ → Set (ℝ × E)) (g : ℕ → ℝ → E → E) (J : Set ℝ) (x : ℝ → E) : Prop :=
  ∀ t ∈ J, ∃ a b r : ℝ, 0 < r ∧ Icc a b ∈ 𝓝 t ∧
    (∀ j, Icc a b ×ˢ closedBall (x t) r ⊆ U j) ∧
    ∃ m : ℝ → ℝ, IntegrableOn m (Icc a b) volume ∧
      ∀ j, AEForAllStates (Icc a b) (closedBall (x t) r)
        (fun q y => ‖g j q y‖ ≤ m q)

def Tube {E : Type u} [NormedAddCommGroup E]
    (U : ℕ → Set (ℝ × E)) (g : ℕ → ℝ → E → E) (I : Set ℝ) (x : ℝ → E)
    (a b : ℝ) : Prop :=
  ∃ c d r : ℝ, c < a ∧ b < d ∧ Icc c d ⊆ I ∧ 0 < r ∧
    (∀ j, ∀ t ∈ Icc c d, ∀ y ∈ closedBall (x t) r, (t,y) ∈ U j) ∧
    ∃ m : ℝ → ℝ, IntegrableOn m (Icc c d) volume ∧ (∀ t, 0 ≤ m t) ∧
      ∀ᵐ t ∂volume.restrict (Icc c d), ∀ j, ∀ y ∈ closedBall (x t) r, ‖g j t y‖ ≤ m t

def Arrival {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : ℕ → Set (ℝ × E)) (g : ℕ → ℝ → E → E) (s : ℝ) (z : E) : Prop :=
  ∀ (τ : ℕ → ℝ) (ξ : ℕ → E), Tendsto τ atTop (𝓝 s) → Tendsto ξ atTop (𝓝 z) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      (∃ K y, MaximalACSolution (U j) (g j) K y ∧ BasedAt K y (τ j) (ξ j)) ∧
      ∀ K y, MaximalACSolution (U j) (g j) K y → BasedAt K y (τ j) (ξ j) →
        s ∈ K ∧ dist (y s) z < ε

def controlType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : ℕ → Set (ℝ × E)} {g : ℕ → ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {a b s : ℝ},
    IsOpen I → ContinuousOn x I → Icc a b ⊆ I → s ∈ Icc a b →
    (∀ j, LocalCaratheodory (U j) (g j)) → CommonSpeed U g (Icc a b) x →
    Tube U g I x a b ∧ Arrival U g s (x s)

def fixedType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {a b s : ℝ},
    IsOpen I → ACSolution V f I x → Icc a b ⊆ I → s ∈ Icc a b →
    LocalCaratheodory V f →
    Tube (fun _ => V) (fun _ => f) I x a b ∧ Arrival (fun _ => V) (fun _ => f) s (x s)

end FourVolumes.EQ02.StartControl
