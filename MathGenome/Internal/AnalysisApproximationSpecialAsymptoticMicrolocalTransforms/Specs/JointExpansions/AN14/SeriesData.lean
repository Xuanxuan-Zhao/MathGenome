import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

noncomputable section
namespace JointExpansions.AN14

def rising (a : ℂ) (n : ℕ) : ℂ := (ascPochhammer ℂ n).eval a

def allowed (c : ℂ) : Prop := ∀ n : ℕ, c ≠ -(n : ℂ)

/-- Series value for allowed c. Use the analytic continuation beyond the disk. -/
def gaussSeries (a b c z : ℂ) : ℂ := ordinaryHypergeometric a b c z

/-- Series value for arbitrary c, including nonpositive integers. -/
def regularizedGaussSeries (a b c z : ℂ) : ℂ := Complex.regularizedGaussHGFun a b c z

def gaussOperator (a b c : ℂ) (y : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * (1 - z) * deriv (deriv y) z + (c - (a + b + 1) * z) * deriv y z - a * b * y z

def wronskian (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z * deriv g z - deriv f z * g z

/-- Chapter 1 branch convention, used for z ∈ Complex.slitPlane. -/
def principalPower (z w : ℂ) : ℂ := Complex.exp (Complex.log z * w)

/-- Domain of the single-valued Gauss continuation. -/
def gaussDomain : Set ℂ := {z | 1 - z ∈ Complex.slitPlane}

namespace Expected
def risingType := ℂ → ℕ → ℂ
def allowedType := ℂ → Prop
def seriesType := ℂ → ℂ → ℂ → ℂ → ℂ
def operatorType := ℂ → ℂ → ℂ → (ℂ → ℂ) → ℂ → ℂ
def wronskianType := (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ
def powerType := ℂ → ℂ → ℂ
def domainType := Set ℂ

def risingProduct : Prop :=
  ∀ (a : ℂ) (n : ℕ), rising a n = ∏ j ∈ Finset.range n, (a + j)
end Expected
end JointExpansions.AN14
