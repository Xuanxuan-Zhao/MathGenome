import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Modulus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set MeasureTheory Real
noncomputable section
namespace FourVolumes.EQ02.Bihari

def Data (s t a : ℝ) (k ω u : ℝ → ℝ) : Prop :=
  s ≤ t ∧ IntegrableOn k (Icc s t) ∧ (∀ᵐ r ∂volume.restrict (Icc s t), 0 ≤ k r) ∧
  ContinuousOn u (Icc s t) ∧ (∀ r ∈ Icc s t, 0 ≤ u r) ∧
  ∀ r ∈ Icc s t, u r ≤ a + ∫ x in s..r, k x * ω (u x)

def estimateSpec : Prop :=
  ∀ {s t a : ℝ} {k ω u G : ℝ → ℝ}, OsgoodModulus ω → Data s t a k ω u → 0 < a →
    (∀ x : ℝ, 0 < x → HasDerivAt G (1 / ω x) x) →
    StrictMonoOn G (Ioi 0) ∧ ∀ b : ℝ, 0 < b → G b = G a + (∫ r in s..t, k r) → u t ≤ b

def zeroSpec : Prop :=
  ∀ {s t : ℝ} {k ω u : ℝ → ℝ}, OsgoodModulus ω → Data s t 0 k ω u →
    ∀ r ∈ Icc s t, u r = 0

def logMod (x : ℝ) := min x 1 - min x 1 * log (min x 1)
def logPrim (x : ℝ) := ∫ r in (1 : ℝ)..x, 1 / logMod r

def exampleFactsSpec : Prop :=
  OsgoodModulus logMod ∧ (∀ x : ℝ, 0 < x → HasDerivAt logPrim (1 / logMod x) x) ∧
  (∀ x : ℝ, 0 < x → x ≤ 1 →
    logMod x = x * log (exp 1 / x) ∧ logPrim x = -log (log (exp 1 / x))) ∧
  ∀ x : ℝ, 1 < x → logMod x = 1

def logarithmicSpec : Prop :=
  ∀ {s t a : ℝ} {k u : ℝ → ℝ}, Data s t a k logMod u → 0 < a → a ≤ 1 →
    let b := exp 1 * (a / exp 1) ^ exp (-(∫ r in s..t, k r))
    b ≤ 1 → u t ≤ b

end FourVolumes.EQ02.Bihari
