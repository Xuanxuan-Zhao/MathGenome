import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Real-time curves for EQ02. Total representatives are only tested on
the specified interval and field domain. Openness and field continuity
are separate hypotheses, allowing the same curves on closed boxes. -/

open Set Filter MeasureTheory
open scoped Topology

noncomputable section
namespace FourVolumes.EQ02
universe u v

def SolutionInterval
    (I : Set ℝ) : Prop :=
  OrdConnected I ∧ I.Nontrivial

def GraphIn {E : Type u}
    (U : Set (ℝ × E)) (I : Set ℝ) (x : ℝ → E) : Prop :=
  ∀ t ∈ I, (t, x t) ∈ U

def BasedAt {E : Type u}
    (I : Set ℝ) (x : ℝ → E) (s : ℝ) (ξ : E) : Prop :=
  s ∈ I ∧ x s = ξ

def ClassicalSolution {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (f : ℝ → E → E) (I : Set ℝ) (x : ℝ → E) : Prop :=
  SolutionInterval I ∧ GraphIn U I x ∧ ContinuousOn x I ∧
  ContinuousOn (fun t => f t (x t)) I ∧
  ∀ t ∈ I, HasDerivWithinAt x (f t (x t)) I t

def ClassicalIVP {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (f : ℝ → E → E) (I : Set ℝ) (x : ℝ → E) (s : ℝ) (ξ : E) : Prop :=
  ClassicalSolution U f I x ∧ BasedAt I x s ξ

def IntegralSolutionAt {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (f : ℝ → E → E) (I : Set ℝ) (x : ℝ → E) (s : ℝ) : Prop :=
  SolutionInterval I ∧ s ∈ I ∧ GraphIn U I x ∧ ContinuousOn x I ∧
  (∀ a ∈ I, ∀ b ∈ I, IntervalIntegrable (fun r => f r (x r)) volume a b) ∧
  ∀ t ∈ I, x t = x s + ∫ r in s..t, f r (x r)

def IntegralIVP {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (f : ℝ → E → E) (I : Set ℝ) (x : ℝ → E) (s : ℝ) (ξ : E) : Prop :=
  IntegralSolutionAt U f I x s ∧ x s = ξ

def IntegralSolution {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (f : ℝ → E → E) (I : Set ℝ) (x : ℝ → E) : Prop :=
  ∃ s, IntegralSolutionAt U f I x s

/-- The second curve extends the first. -/
def ExtendsCurve {E : Type u}
    (I : Set ℝ) (x : ℝ → E) (J : Set ℝ) (y : ℝ → E) : Prop :=
  I ⊆ J ∧ EqOn y x I

def SameCurve {E : Type u}
    (I : Set ℝ) (x : ℝ → E) (J : Set ℝ) (y : ℝ → E) : Prop :=
  I = J ∧ EqOn x y I

def MaximalClassicalSolution {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (f : ℝ → E → E) (I : Set ℝ) (x : ℝ → E) : Prop :=
  ClassicalSolution U f I x ∧
  ∀ J y, ClassicalSolution U f J y → ExtendsCurve I x J y → J ⊆ I

def MaximalIntegralSolution {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (f : ℝ → E → E) (I : Set ℝ) (x : ℝ → E) : Prop :=
  IntegralSolution U f I x ∧
  ∀ J y, IntegralSolution U f J y → ExtendsCurve I x J y → J ⊆ I

def TwoSidedLocalUniqueness {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (f : ℝ → E → E) : Prop :=
  ∀ I x J y, ClassicalSolution U f I x → ClassicalSolution U f J y →
    ∀ s ∈ I ∩ J, x s = y s → x =ᶠ[𝓝[I ∩ J] s] y

/-- Use this domain in all solution predicates to constrain even maximal extensions to T. -/
def TimeRestriction {E : Type u}
    (T : Set ℝ) (U : Set (ℝ × E)) : Set (ℝ × E) :=
  {z ∈ U | z.1 ∈ T}

def RelativelyOpenDomain {E : Type u} [TopologicalSpace E]
    (T : Set ℝ) (U : Set (ℝ × E)) : Prop :=
  U ⊆ T ×ˢ univ ∧ ∀ z ∈ U, U ∈ 𝓝[T ×ˢ univ] z

def DomainSlice {E : Type u} {P : Type v}
    (U : Set ((ℝ × E) × P)) (p : P) : Set (ℝ × E) :=
  {z | (z, p) ∈ U}

def FieldSlice {E : Type u} {P : Type v}
    (f : ℝ → E → P → E) (p : P) : ℝ → E → E :=
  fun t x => f t x p

def RelativeParameterDomain {E : Type u} {P : Type v} [TopologicalSpace E] [TopologicalSpace P]
    (T : Set ℝ) (U : Set ((ℝ × E) × P)) : Prop :=
  U ⊆ (T ×ˢ univ) ×ˢ univ ∧ ∀ z ∈ U, U ∈ 𝓝[(T ×ˢ univ) ×ˢ univ] z

def LocalStateLipschitzWithin {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Type v} [TopologicalSpace P]
    (T : Set ℝ) (U : Set ((ℝ × E) × P)) (f : ℝ → E → P → E) : Prop :=
  ∀ z ∈ U, z.1.1 ∈ T ∧
    ∃ A ∈ 𝓝[T] z.1.1, ∃ B ∈ 𝓝 z.1.2, ∃ D ∈ 𝓝 z.2,
      A ⊆ T ∧ (A ×ˢ B) ×ˢ D ⊆ U ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ A, ∀ x ∈ B, ∀ y ∈ B, ∀ p ∈ D,
        ‖f t x p - f t y p‖ ≤ L * ‖x - y‖

def LocalStateLipschitz {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Type v} [TopologicalSpace P]
    (U : Set ((ℝ × E) × P)) (f : ℝ → E → P → E) : Prop :=
  LocalStateLipschitzWithin univ U f

/-- The unparameterized condition, with T = univ for unrestricted time. -/
def LocalStateLipschitzOnTime {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (T : Set ℝ) (U : Set (ℝ × E)) (f : ℝ → E → E) : Prop :=
  LocalStateLipschitzWithin T {z : (ℝ × E) × Unit | z.1 ∈ U} (fun t x _ => f t x)

namespace CurveTypes

def SolutionInterval := ∀ 
    (_I : Set ℝ), Prop

def GraphIn := ∀ {E : Type u}
    (_U : Set (ℝ × E)) (_I : Set ℝ) (_x : ℝ → E), Prop

def BasedAt := ∀ {E : Type u}
    (_I : Set ℝ) (_x : ℝ → E) (_s : ℝ) (_ξ : E), Prop

def ClassicalSolution := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (_U : Set (ℝ × E)) (_f : ℝ → E → E) (_I : Set ℝ) (_x : ℝ → E), Prop

def ClassicalIVP := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (_U : Set (ℝ × E)) (_f : ℝ → E → E) (_I : Set ℝ) (_x : ℝ → E) (_s : ℝ) (_ξ : E), Prop

def IntegralSolutionAt := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (_U : Set (ℝ × E)) (_f : ℝ → E → E) (_I : Set ℝ) (_x : ℝ → E) (_s : ℝ), Prop

def IntegralIVP := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (_U : Set (ℝ × E)) (_f : ℝ → E → E) (_I : Set ℝ) (_x : ℝ → E) (_s : ℝ) (_ξ : E), Prop

def IntegralSolution := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (_U : Set (ℝ × E)) (_f : ℝ → E → E) (_I : Set ℝ) (_x : ℝ → E), Prop

def ExtendsCurve := ∀ {E : Type u}
    (_I : Set ℝ) (_x : ℝ → E) (_J : Set ℝ) (_y : ℝ → E), Prop

def SameCurve := ∀ {E : Type u}
    (_I : Set ℝ) (_x : ℝ → E) (_J : Set ℝ) (_y : ℝ → E), Prop

def MaximalClassicalSolution := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (_U : Set (ℝ × E)) (_f : ℝ → E → E) (_I : Set ℝ) (_x : ℝ → E), Prop

def MaximalIntegralSolution := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (_U : Set (ℝ × E)) (_f : ℝ → E → E) (_I : Set ℝ) (_x : ℝ → E), Prop

def TwoSidedLocalUniqueness := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (_U : Set (ℝ × E)) (_f : ℝ → E → E), Prop

def TimeRestriction := ∀ {E : Type u}
    (_T : Set ℝ) (_U : Set (ℝ × E)), Set (ℝ × E)

def RelativelyOpenDomain := ∀ {E : Type u} [TopologicalSpace E]
    (_T : Set ℝ) (_U : Set (ℝ × E)), Prop

def DomainSlice := ∀ {E : Type u} {P : Type v}
    (_U : Set ((ℝ × E) × P)) (_p : P), Set (ℝ × E)

def FieldSlice := ∀ {E : Type u} {P : Type v}
    (_f : ℝ → E → P → E) (_p : P), ℝ → E → E

def RelativeParameterDomain := ∀ {E : Type u} {P : Type v} [TopologicalSpace E] [TopologicalSpace P]
    (_T : Set ℝ) (_U : Set ((ℝ × E) × P)), Prop

def LocalStateLipschitzWithin := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Type v} [TopologicalSpace P]
    (_T : Set ℝ) (_U : Set ((ℝ × E) × P)) (_f : ℝ → E → P → E), Prop

def LocalStateLipschitz := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Type v} [TopologicalSpace P]
    (_U : Set ((ℝ × E) × P)) (_f : ℝ → E → P → E), Prop

def LocalStateLipschitzOnTime := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (_T : Set ℝ) (_U : Set (ℝ × E)) (_f : ℝ → E → E), Prop

end CurveTypes
end FourVolumes.EQ02
