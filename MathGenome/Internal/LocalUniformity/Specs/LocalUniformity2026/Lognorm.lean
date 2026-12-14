import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LocalGowers
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Loglaw

open Filter
open scoped Topology

namespace LocalUniformity.LognormSpec

noncomputable section

def localNormType := ℕ → ℕ → ℕ → ℝ

/-- The Liouville interval norm at integer center `m` and length `L`. -/
def localNorm : localNormType :=
  fun r L m => CubeSpec.intervalGowers r ⟨(m : ℝ), (L : ℝ)⟩ (zeroExtend liouville)

def dyadicMean (r L Y : ℕ) : ℝ :=
  (∑ m ∈ Finset.Ico Y (2 * Y), localNorm r L m) / (Y : ℝ)

def dyadicSupType := ℕ → ℕ → ℝ

/-- The supremum of the dyadic means over integer starting points at least `L`. -/
def dyadicSup : dyadicSupType :=
  fun r L => sSup (dyadicMean r L '' Set.Ici L)

def logWindows : Filter (ℝ × ℝ) :=
  Filter.comap Prod.snd atTop ⊓ 𝓟 {p | LogAdmissible p.1 p.2}

def logLocalMean (r L A : ℕ) (p : ℝ × ℝ) : ℝ :=
  (LoglawSpec.harmonicExpectation p.1 p.2 (fun n => (localNorm r L (A * n) : ℂ))).re

def dyadicVanishesStatement : Prop :=
  ∀ r : ℕ, 2 ≤ r → Tendsto (dyadicSup r) atTop (𝓝 0)

def logarithmicVanishesStatement : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ A : ℕ, 1 ≤ A →
    Tendsto (fun L => limsup (logLocalMean r L A) logWindows) atTop (𝓝 0)

end
end LocalUniformity.LognormSpec
