import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.WindowDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubeForms
import Mathlib.Order.LiminfLimsup

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89

noncomputable section

open LocalUniformity (CubeVertex ShortInterval)
open LocalUniformity.CubeSpec (position cornerProduct intervalCubes intervalGowers)

abbrev CubeTuple (s : ℕ) := ℤ × (Fin s → ℤ)

/-- The half-open real interval containing precisely the integer indices in `[m]`. -/
def blockInterval (m : ℕ) : ShortInterval := ⟨-1, m⟩

/-- All cubes on the zero-based block, allowing coincident vertices. -/
def cubes (s m : ℕ) : Finset (CubeTuple s) :=
  intervalCubes s (blockInterval m)

/-- The normalized norm on a word indexed by the integers in `[m]`. -/
def blockGowers (s m : ℕ) (f : IntegerSequence) : ℝ :=
  intervalGowers s (blockInterval m) f

/-- The paper's local cube norm for a word of length `m > 0` starting at `n > 0`. -/
def A (s m : ℕ) (b : ArithmeticSequence) (n : ℕ) : ℝ :=
  blockGowers s m (fun i => zeroExtend b ((n : ℤ) + i))

/-- The logarithmically weighted mean on `(x, R*x]`, used for `R ≥ 2`. -/
def logCubeAverage (s m : ℕ) (b : ArithmeticSequence) (x R : ℝ) : ℝ :=
  (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊R * x⌋₊, A s m b n / (n : ℝ)) / log R

/-- At fixed positive length and `R ≥ 2`, the upper limit over real lower cutoffs. -/
def Q (s m : ℕ) (b : ArithmeticSequence) (R : ℝ) : ℝ :=
  limsup (fun x : ℝ => logCubeAverage s m b x R) atTop

/-- The lower limit over real scale factors. Eventually these are at least two. -/
def u (s m : ℕ) (b : ArithmeticSequence) : ℝ :=
  liminf (Q s m b) atTop

/-- The logarithmic window test at one fixed order. -/
def C_s (s : ℕ) (b : ArithmeticSequence) : Prop :=
  liminf (fun m : ℕ => u s m b) atTop = 0

def C (b : ArithmeticSequence) : Prop :=
  ∀ s : ℕ, 2 ≤ s → C_s s b

/-- The mean over integer starts in `(X, 2*X]`, divided by the real cutoff. -/
def dyadicCubeAverage (s m : ℕ) (b : ArithmeticSequence) (X : ℝ) : ℝ :=
  (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, A s m b n) / X

/-- Joint divergence of the real cutoff and integer length, with the length admissible. -/
def ordinaryWindows : Filter (ℝ × ℕ) :=
  atTop ⊓ 𝓟 {p : ℝ × ℕ | 1 ≤ p.2 ∧ (p.2 : ℝ) ≤ p.1}

def U (b : ArithmeticSequence) : Prop :=
  ∀ s : ℕ, 2 ≤ s →
    Tendsto (fun p : ℝ × ℕ => dyadicCubeAverage s p.2 b p.1) ordinaryWindows (𝓝 0)

/-- The distinctness condition on the signed subset sums of the steps. -/
def DistinctCubeShifts {s : ℕ} (h : Fin s → ℤ) : Prop :=
  Function.Injective (position 0 h)

/-- The fixed-shift, parity-conjugated product, with zero at nonpositive arguments. -/
def cubeCorrelation {s : ℕ} (b : ArithmeticSequence) (h : Fin s → ℤ) :
    ArithmeticSequence :=
  fun n => cornerProduct (fun _ => zeroExtend b) (n : ℤ) h

def B (b : ArithmeticSequence) : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∀ h : Fin s → ℤ, DistinctCubeShifts h →
    Tendsto (fun N : ℕ => prefixAverage (N : ℝ) (cubeCorrelation b h)) atTop (𝓝 0)

namespace CubesDefsSpec

def cubeTupleType := ℕ → Type
def blockIntervalType := ℕ → ShortInterval
def cubesType := (s m : ℕ) → Finset (CubeTuple s)
def blockGowersType := ℕ → ℕ → IntegerSequence → ℝ
def aType := ℕ → ℕ → ArithmeticSequence → ℕ → ℝ
def logCubeAverageType := ℕ → ℕ → ArithmeticSequence → ℝ → ℝ → ℝ
def qType := ℕ → ℕ → ArithmeticSequence → ℝ → ℝ
def uType := ℕ → ℕ → ArithmeticSequence → ℝ
def cOrderType := ℕ → ArithmeticSequence → Prop
def cType := ArithmeticSequence → Prop
def dyadicCubeAverageType := ℕ → ℕ → ArithmeticSequence → ℝ → ℝ
def ordinaryWindowsType := Filter (ℝ × ℕ)
def uTestType := ArithmeticSequence → Prop
def distinctCubeShiftsType := ∀ {s : ℕ}, (Fin s → ℤ) → Prop
def cubeCorrelationType := ∀ {s : ℕ}, ArithmeticSequence → (Fin s → ℤ) → ArithmeticSequence
def bType := ArithmeticSequence → Prop

def memCubesStatement : Prop :=
  ∀ {s m : ℕ} {i : ℤ} {h : Fin s → ℤ},
    (i, h) ∈ cubes s m ↔ ∀ ω : CubeVertex s,
      0 ≤ i + ∑ j ∈ ω, h j ∧ i + ∑ j ∈ ω, h j < (m : ℤ)

def blockGowersFormulaStatement : Prop :=
  ∀ (s m : ℕ) (f : IntegerSequence),
    blockGowers s m f =
      ((∑ c ∈ cubes s m, cornerProduct (fun _ => f) c.1 c.2) /
        ((cubes s m).card : ℂ)).re ^ ((2 ^ s : ℝ)⁻¹)

def logCubeAverageEqStatement : Prop :=
  ∀ (s m : ℕ) (b : ArithmeticSequence) (x R : ℝ), R ≠ 0 →
    logCubeAverage s m b x R = (logAverage (R * x) R (fun n => (A s m b n : ℂ))).re

def eventuallyOrdinaryWindowsStatement : Prop :=
  ∀ P : ℝ → ℕ → Prop,
    (∀ᶠ p : ℝ × ℕ in ordinaryWindows, P p.1 p.2) ↔
      ∃ (X₀ : ℝ) (m₀ : ℕ), 1 ≤ m₀ ∧
        ∀ (X : ℝ) (m : ℕ), X₀ ≤ X → m₀ ≤ m → (m : ℝ) ≤ X → P X m

def ordinaryLocalUniformityIffStatement : Prop :=
  ∀ b : ArithmeticSequence, U b ↔
    ∀ (s : ℕ), 2 ≤ s → ∀ ε : ℝ, 0 < ε →
      ∃ (X₀ : ℝ) (m₀ : ℕ), 1 ≤ m₀ ∧
        ∀ (X : ℝ) (m : ℕ), X₀ ≤ X → m₀ ≤ m → (m : ℝ) ≤ X →
          |dyadicCubeAverage s m b X| < ε

end CubesDefsSpec

end
end OrdinaryV89
