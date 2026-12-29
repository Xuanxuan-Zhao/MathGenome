import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.BoxIteration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
open Set Filter Real
open scoped Topology
namespace FourVolumes.EQ02.Clocks

def slow (_t x : ℝ) := √|x|
def fast (_t x : ℝ) := 2 * √(max x 0)
def reverseField (t x : ℝ) := 2*t - 2 * √(max x 0)
def waitPath (a t : ℝ) := (max (t-a) 0)^2
def delay (a t : ℝ) := waitPath a t / 4
def lifetime := Ioo (-(π/2)) (π/2)
def solves (f : ℝ → ℝ → ℝ) (I : Set ℝ) (x : ℝ → ℝ) :=
  ClassicalIVP univ f I x 0 0

/-- Unrestricted Picard integral from the zero datum, evaluated on total representatives. -/
def iter (f : ℝ → ℝ → ℝ) (n : ℕ) :=
  (fun z : ℝ → ℝ => fun t => ∫ r in (0:ℝ)..t, f r (z r))^[n] (fun _ => 0)

namespace Expected
universe u
def existence : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E → E) (s : ℝ) (ξ : E) (a b M h : ℝ),
    0 < a → 0 < b → 0 < h → h ≤ a → M*h ≤ b →
    ContinuousOn (Function.uncurry f) (ClosedBox s a ξ b) →
    (∀ p ∈ ClosedBox s a ξ b, ‖f p.1 p.2‖ ≤ M) →
    ∃ x, ClassicalIVP (ClosedBox s a ξ b) f (Icc (s-h) (s+h)) x s ξ

def waiting : Prop :=
  solves fast univ (fun _ => 0) ∧
  ∀ a : ℝ, 0 ≤ a → solves fast univ (waitPath a) ∧ waitPath a (a+1) = 1 ∧
    solves slow univ (delay a) ∧ HasDerivAt (delay a) 0 a

def heights : Prop :=
  ∀ y : ℝ, (y ∈ Icc (0:ℝ) 1 ↔ ∃ a : ℝ, 0 ≤ a ∧ delay a 2 = y) ∧
    (y ∈ Icc (0:ℝ) 1 ↔ ∃ I x, solves slow I x ∧ 2 ∈ I ∧ x 2 = y)

def forward : Prop :=
  (∃ x, solves reverseField (Ici 0) x) ∧
  ∀ I J x y, solves reverseField I x → solves reverseField J y →
    EqOn x y (I ∩ J ∩ Ici 0)

def iteration : Prop :=
  Continuous (Function.uncurry slow) ∧ Continuous (Function.uncurry reverseField) ∧
  solves slow univ (fun _ => 0) ∧ (∀ n t, iter slow n t = 0) ∧
  (∀ n t, 0 ≤ t → iter reverseField (2*n) t = 0 ∧ iter reverseField (2*n+1) t = t^2) ∧
  ∀ t : ℝ, 0 < t → ¬ ∃ l, Tendsto (fun n => iter reverseField n t) atTop (𝓝 l)

def tangent : Prop :=
  solves (fun _ x => 1+x^2) lifetime tan ∧ 2 ∉ lifetime ∧
  (∀ I x, solves (fun _ x => 1+x^2) I x → I ⊆ lifetime ∧
    ∀ t ∈ I, arctan (x t) = t ∧ x t = tan t) ∧
  ∀ y : ℝ, 0 < y → 0 < arctan y ∧ arctan y ∈ lifetime ∧ tan (arctan y) = y

end Expected
end FourVolumes.EQ02.Clocks
