import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ACCurves

open Set MeasureTheory
open scoped Topology

noncomputable section
namespace FourVolumes.EQ02
universe u

/-- Section measurability is for completed Lebesgue measure on J, with Borel
state space. The envelope has a single exceptional set for the whole ball. -/
def CaratheodoryOn {E : Type u} [NormedAddCommGroup E]
    (J : Set ℝ) (B : Set E) (f : ℝ → E → E) : Prop :=
  (∀ x ∈ B, @TimeAEMeasurable E (borel E) J (fun t => f t x)) ∧
  (∀ᵐ t ∂volume.restrict J, ContinuousOn (f t) B) ∧
  ∃ m : ℝ → ℝ, IntegrableOn m J volume ∧ (∀ᵐ t ∂volume.restrict J, 0 ≤ m t) ∧
    AEForAllStates J B (fun t x => ‖f t x‖ ≤ m t)

/-- One integrable rate and a common exceptional set for all pairs. -/
def IntegrableStateLipschitzOn {E : Type u} [NormedAddCommGroup E]
    (J : Set ℝ) (B : Set E) (f : ℝ → E → E) : Prop :=
  ∃ ℓ : ℝ → ℝ, IntegrableOn ℓ J volume ∧ (∀ᵐ t ∂volume.restrict J, 0 ≤ ℓ t) ∧
    AEForAllStates J (B ×ˢ B) (fun t p =>
      ‖f t p.1 - f t p.2‖ ≤ ℓ t * ‖p.1 - p.2‖)

/-- A closed neighborhood cylinder at each datum. For the conditions below,
restriction to smaller cylinders preserves the witnesses by restriction of
the time measure and inclusion of the state sets. -/
def LocallyOnCylinders {E : Type u} [NormedAddCommGroup E]
    (T : Set ℝ) (U : Set (ℝ × E)) (P : Set ℝ → Set E → Prop) : Prop :=
  ∀ z ∈ U, ∃ a b r : ℝ, 0 < r ∧ Icc a b ⊆ T ∧ Icc a b ∈ 𝓝[T] z.1 ∧
    Icc a b ×ˢ Metric.closedBall z.2 r ⊆ U ∧ P (Icc a b) (Metric.closedBall z.2 r)

def LocalCaratheodory {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Set (ℝ × E)) (f : ℝ → E → E) : Prop :=
  IsOpen U ∧ LocallyOnCylinders univ U (fun J B => CaratheodoryOn J B f)

def LocalCaratheodoryLipschitz {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Set (ℝ × E)) (f : ℝ → E → E) : Prop :=
  IsOpen U ∧ LocallyOnCylinders univ U (fun J B =>
    CaratheodoryOn J B f ∧ IntegrableStateLipschitzOn J B f)

def RelativeCaratheodory {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (T : Set ℝ) (U : Set (ℝ × E)) (f : ℝ → E → E) : Prop :=
  SolutionInterval T ∧ RelativelyOpenDomain T U ∧
    LocallyOnCylinders T U (fun J B => CaratheodoryOn J B f)

def RelativeCaratheodoryLipschitz {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (T : Set ℝ) (U : Set (ℝ × E)) (f : ℝ → E → E) : Prop :=
  SolutionInterval T ∧ RelativelyOpenDomain T U ∧
    LocallyOnCylinders T U (fun J B =>
      CaratheodoryOn J B f ∧ IntegrableStateLipschitzOn J B f)

/- In either setting use ACSolution U f I x and ACIVP U f I x s ξ directly.
For relative domains GraphIn already forces I ⊆ T. -/
namespace CaratheodoryTypes

def CylinderCondition := ∀ {E : Type u} [NormedAddCommGroup E],
  Set ℝ → Set E → (ℝ → E → E) → Prop

def LocallyOnCylinders := ∀ {E : Type u} [NormedAddCommGroup E],
  Set ℝ → Set (ℝ × E) → (Set ℝ → Set E → Prop) → Prop

def OpenCondition := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E], Set (ℝ × E) → (ℝ → E → E) → Prop

def RelativeCondition := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E], Set ℝ → Set (ℝ × E) → (ℝ → E → E) → Prop

end CaratheodoryTypes
end FourVolumes.EQ02
