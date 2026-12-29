import Mathlib.Basic.Real.Sign
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ACVector
import Mathlib.Analysis.Real.Sqrt

open Set MeasureTheory
noncomputable section
namespace FourVolumes.EQ02.Merging

def OneSided (U : Set (ℝ × ℝ)) (I : Set ℝ) (f : ℝ → ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict I, ∀ a b : ℝ, (t,a) ∈ U → (t,b) ∈ U → b < a →
    f t a - f t b ≤ L * (a - b)

def field (x : ℝ) : ℝ := Real.sqrt (-x) - Real.sqrt x

def path (s ξ t : ℝ) : ℝ := max (Real.sqrt ξ - (t - s) / 2) 0 ^ 2

end FourVolumes.EQ02.Merging

open FourVolumes.EQ02 FourVolumes.EQ02.Merging
namespace Specs.FourVolumes.EQ02.Merging

def comparisonType : Prop :=
  ∀ {U : Set (ℝ × ℝ)} {I : Set ℝ} {f : ℝ → ℝ → ℝ} {L s : ℝ} {y z : ℝ → ℝ},
    OrdConnected I → s ∈ I → GraphIn U I y → GraphIn U I z →
    LocallyACOn I y → LocallyACOn I z → OneSided U I f L → y s ≤ z s →
    (∀ᵐ r ∂volume.restrict I, deriv y r - f r (y r) ≤ deriv z r - f r (z r)) →
    ∀ t ∈ I, s ≤ t → y t ≤ z t

def forward_uniqueType : Prop :=
  ∀ {U : Set (ℝ × ℝ)} {I J : Set ℝ} {f : ℝ → ℝ → ℝ} {L s ξ : ℝ} {y z : ℝ → ℝ},
    ACIVP U f I y s ξ → ACIVP U f J z s ξ → OneSided U (I ∩ J) f L →
    ∀ t ∈ I ∩ J, s ≤ t → y t = z t

def field_propertiesType : Prop :=
  (∀ x, field x = -Real.sign x * Real.sqrt |x|) ∧ Continuous field ∧ Antitone field ∧
    OneSided univ univ (fun _ => field) 0

def merging_exampleType : Prop :=
  ∀ s ξ : ℝ, 0 < ξ →
    ClassicalIVP univ (fun _ => field) univ (path s ξ) s ξ ∧
    ClassicalIVP univ (fun _ => field) univ (fun _ => 0) s 0 ∧
    (∀ t, t < s + 2 * Real.sqrt ξ → 0 < path s ξ t) ∧
    (∀ t, s + 2 * Real.sqrt ξ ≤ t → path s ξ t = 0 ∧ HasDerivAt (path s ξ) 0 t) ∧
    (∀ T : ℝ → ℝ, (∀ x η, ClassicalIVP univ (fun _ => field) univ x s η →
      T η = x (s + 2 * Real.sqrt ξ)) → ¬ Function.Injective T)

end Specs.FourVolumes.EQ02.Merging
