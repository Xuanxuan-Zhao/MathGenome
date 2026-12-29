import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C06_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.JetReduction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open Set Real
open scoped Topology
namespace FourVolumes.EQ02.C06_12Spec
local notation "V" => EuclideanSpace ℝ (Fin 2)

def pair (y p : ℝ) : V := WithLp.toLp 2 ![y,p]

def Regular (T : Set ℝ) (U : Set (ℝ × V)) (f : ℝ → V → ℝ) : Prop :=
  SolutionInterval T ∧ RelativelyOpenDomain T U ∧ ContinuousOn (Function.uncurry f) U ∧
  ∀ t x, (t,x) ∈ U →
    ∃ A ∈ 𝓝[T] t, ∃ B ∈ 𝓝 x, A ⊆ T ∧ A ×ˢ B ⊆ U ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ r ∈ A, ∀ y ∈ B, ∀ z ∈ B,
        ‖f r y - f r z‖ ≤ L * ‖y - z‖

def IncreasingY (U : Set (ℝ × V)) (f : ℝ → V → ℝ) : Prop :=
  ∀ t x z, (t,x) ∈ U → (t,z) ∈ U → x 0 ≤ z 0 → x 1 = z 1 → f t x ≤ f t z

def Path (U : Set (ℝ × V)) (I : Set ℝ) (y p a : ℝ → ℝ) : Prop :=
  SolutionInterval I ∧ GraphIn U I (fun r => pair (y r) (p r)) ∧
  ∀ r ∈ I, HasDerivWithinAt y (p r) I r ∧ HasDerivWithinAt p (a r) I r

def comparison : Prop :=
  ∀ {T I J : Set ℝ} {U : Set (ℝ × V)} {f : ℝ → V → ℝ}
    {u p a v q b : ℝ → ℝ} {s t : ℝ},
    Regular T U f → IncreasingY U f → Path U I u p a → Path U J v q b →
    s ∈ I → s ∈ J → t ∈ I → t ∈ J → u s ≤ v s →
    (∀ r ∈ uIcc s t, a r - f r (pair (u r) (p r)) ≤ b r - f r (pair (v r) (q r))) →
    (s ≤ t → p s ≤ q s → u t ≤ v t ∧ p t ≤ q t) ∧
    (t ≤ s → q s ≤ p s → u t ≤ v t ∧ q t ≤ p t)

def oscillator : Prop :=
  Regular univ univ (fun _ x => -x 0) ∧ ¬ IncreasingY univ (fun _ x => -x 0) ∧
  Path univ univ 0 0 0 ∧ Path univ univ sin cos (fun r => -sin r) ∧
  (0 ≤ sin 0 ∧ 0 ≤ cos 0) ∧
  (∀ r ∈ Ioo (π/2) (π + π/2), cos r < 0) ∧
  (∀ r ∈ Ioo π (2*π), sin r < 0)

end FourVolumes.EQ02.C06_12Spec
