import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! EQ02, Chapter 5. The state space is a finite-dimensional real inner product
space, so the norm and continuous linear map norm are Euclidean. Use the
zero-solution predicates with the translated domain and field for a moving
reference. As in ClassicalSolution, the field hypotheses are separate. -/

open Set Filter
open scoped Topology
noncomputable section
namespace FourVolumes.EQ02
universe u

def EuclideanOperatorNorm {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E →L[ℝ] E) : ℝ :=
  ‖L‖

def StabilityReference {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (f : ℝ → E → E) (ref : ℝ → E) : Prop :=
  RelativelyOpenDomain (Ici 0) U ∧ ContinuousOn (Function.uncurry f) U ∧
  ClassicalSolution U f (Ici 0) ref

def ReferenceError {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ref : ℝ → E) (x : ℝ → E) : ℝ → E :=
  fun t => x t - ref t

def ErrorDomain {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (ref : ℝ → E) : Set (ℝ × E) :=
  {p | 0 ≤ p.1 ∧ (p.1, ref p.1 + p.2) ∈ U}

def ErrorField {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E → E) (ref : ℝ → E) : ℝ → E → E :=
  fun t z => f t (ref t + z) - f t (ref t)

/-- Every maximal branch with the indicated initial bound must exist for the entire future. -/
def AllFutureBranches {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (f : ℝ → E → E) (s : ℝ) (r : ℝ) (P : (ℝ → E) → Prop) : Prop :=
  ∀ I z, MaximalClassicalSolution U f I z → s ∈ I → ‖z s‖ < r →
    Ici s ⊆ I ∧ P z

def StableAt {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (f : ℝ → E → E) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    AllFutureBranches U f s δ (fun z => ∀ t ≥ s, ‖z t‖ < ε)

def LocallyAttractiveAt {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (f : ℝ → E → E) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∃ r : ℝ, 0 < r ∧
    AllFutureBranches U f s r (fun z => Tendsto z atTop (𝓝 0))

def AsymptoticallyStableAt {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (f : ℝ → E → E) (s : ℝ) : Prop :=
  StableAt U f s ∧ LocallyAttractiveAt U f s

def UniformlyStable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (f : ℝ → E → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s ≥ 0,
    AllFutureBranches U f s δ (fun z => ∀ t ≥ s, ‖z t‖ < ε)

def UniformlyLocallyAttractive {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (f : ℝ → E → E) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ s ≥ 0,
    AllFutureBranches U f s r (fun z => ∀ t ≥ s + T, ‖z t‖ < ε)

def UniformlyAsymptoticallyStable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (f : ℝ → E → E) : Prop :=
  UniformlyStable U f ∧ UniformlyLocallyAttractive U f

def ExponentialEstimateAt {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (f : ℝ → E → E) (s : ℝ) (r C α : ℝ) : Prop :=
  AllFutureBranches U f s r (fun z => ∀ t ≥ s,
    ‖z t‖ ≤ C * Real.exp (-α * (t - s)) * ‖z s‖)

def LocallyExponentiallyStableAt {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (f : ℝ → E → E) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∃ r C α : ℝ, 0 < r ∧ 0 < C ∧ 0 < α ∧
    ExponentialEstimateAt U f s r C α

def UniformlyLocallyExponentiallyStable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (f : ℝ → E → E) : Prop :=
  ∃ r C α : ℝ, 0 < r ∧ 0 < C ∧ 0 < α ∧
    ∀ s ≥ 0, ExponentialEstimateAt U f s r C α

def PositiveDefiniteNearZero {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : E → ℝ) : Prop :=
  V 0 = 0 ∧ ∀ᶠ x in 𝓝 (0 : E), x ≠ 0 → 0 < V x

def LyapunovDerivative {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : E → ℝ) (f : E → E) : E → ℝ :=
  fun x => fderiv ℝ V x (f x)

def PositivelyInvariant {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set E) (f : E → E) (K : Set E) : Prop :=
  K ⊆ Ω ∧ ∀ I x, ClassicalSolution (univ ×ˢ Ω) (fun _ => f) I x →
    ∀ s ∈ I, x s ∈ K → ∀ t ∈ I, s ≤ t → x t ∈ K

def CompleteOrbitIn {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set E) (f : E → E) (K : Set E) (x : ℝ → E) : Prop :=
  ClassicalSolution (univ ×ˢ Ω) (fun _ => f) univ x ∧ ∀ t, x t ∈ K

namespace StabilityTypes

def EuclideanOperatorNorm := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (_L : E →L[ℝ] E), ℝ

def StabilityReference := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (_U : Set (ℝ × E)) (_f : ℝ → E → E) (_ref : ℝ → E), Prop

def ReferenceError := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (_ref : ℝ → E) (_x : ℝ → E), ℝ → E

def ErrorDomain := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (_U : Set (ℝ × E)) (_ref : ℝ → E), Set (ℝ × E)

def ErrorField := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (_f : ℝ → E → E) (_ref : ℝ → E), ℝ → E → E

def AllFutureBranches := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (_U : Set (ℝ × E)) (_f : ℝ → E → E) (_s : ℝ) (_r : ℝ) (_P : (ℝ → E) → Prop), Prop

def StableAt := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (_U : Set (ℝ × E)) (_f : ℝ → E → E) (_s : ℝ), Prop

def LocallyAttractiveAt := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (_U : Set (ℝ × E)) (_f : ℝ → E → E) (_s : ℝ), Prop

def AsymptoticallyStableAt := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (_U : Set (ℝ × E)) (_f : ℝ → E → E) (_s : ℝ), Prop

def UniformlyStable := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (_U : Set (ℝ × E)) (_f : ℝ → E → E), Prop

def UniformlyLocallyAttractive := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (_U : Set (ℝ × E)) (_f : ℝ → E → E), Prop

def UniformlyAsymptoticallyStable := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (_U : Set (ℝ × E)) (_f : ℝ → E → E), Prop

def ExponentialEstimateAt := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (_U : Set (ℝ × E)) (_f : ℝ → E → E) (_s : ℝ) (_r _C _α : ℝ), Prop

def LocallyExponentiallyStableAt := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (_U : Set (ℝ × E)) (_f : ℝ → E → E) (_s : ℝ), Prop

def UniformlyLocallyExponentiallyStable := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (_U : Set (ℝ × E)) (_f : ℝ → E → E), Prop

def PositiveDefiniteNearZero := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (_V : E → ℝ), Prop

def LyapunovDerivative := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (_V : E → ℝ) (_f : E → E), E → ℝ

def PositivelyInvariant := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (_Ω : Set E) (_f : E → E) (_K : Set E), Prop

def CompleteOrbitIn := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (_Ω : Set E) (_f : E → E) (_K : Set E) (_x : ℝ → E), Prop

end StabilityTypes

def ReferenceErrorDerivativeType := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (f : ℝ → E → E) (ref : ℝ → E) (I : Set ℝ) (x : ℝ → E),
    StabilityReference U f ref → ClassicalSolution U f I x →
    ∀ t ∈ I, HasDerivWithinAt (ReferenceError ref x)
      (ErrorField f ref t (ReferenceError ref x t)) I t

end FourVolumes.EQ02
