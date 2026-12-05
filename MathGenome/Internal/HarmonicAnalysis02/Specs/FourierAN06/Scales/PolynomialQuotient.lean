import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.MomentTests
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-! Fourier flatness and the canonical restriction identification in AN06-D04-05. -/

open MeasureTheory
open scoped Topology

universe u

namespace Specs.FourierAN06.Scales

open Specs.AN06.Fourier

noncomputable section

def fourierMomentJetsType : Prop :=
  ∀ {d n : ℕ} (w : Fin n → Fin d) (v : Schwartz d),
    iteratedFDeriv ℝ n (schwartzFourier d v : Euclidean d → ℂ) 0
        (fun j => coordinateBasis d (w j)) =
      (-(2 * (Real.pi : ℂ) * Complex.I)) ^ n *
        ∫ x, monomial (fun i => (List.ofFn w).count i) x * v x ∂volume

def memMomentTestsIffFourierFlatType : Prop :=
  ∀ {d : ℕ} (v : Schwartz d), v ∈ momentTests d ↔
    ∀ n : ℕ, iteratedFDeriv ℝ n (schwartzFourier d v : Euclidean d → ℂ) 0 = 0

def fourierMomentTestsType : Prop :=
  ∀ d : ℕ,
    IsClosed {v : Schwartz d | ∀ n : ℕ, iteratedFDeriv ℝ n (v : Euclidean d → ℂ) 0 = 0} ∧
    schwartzFourier d '' (momentTests d : Set (Schwartz d)) =
      {v : Schwartz d | ∀ n : ℕ, iteratedFDeriv ℝ n (v : Euclidean d → ℂ) 0 = 0}

def restrictSurjectiveType : Prop :=
  ∀ d : ℕ, Function.Surjective (restrict d)

def restrictKerType : Prop :=
  ∀ d : ℕ, (restrict d).ker = polynomials d

/-- The quotient has its quotient topology from the tempered dual with pointwise testing. -/
def polynomialQuotientIdentificationType : Prop :=
  ∀ d : ℕ, ∃ e : PolynomialQuotient d ≃L[ℂ] MomentDual d,
    (∀ (T : Tempered.Distribution d) (v : momentTests d), e ((polynomials d).mkQ T) v = T v) ∧
    ∀ {ι : Type u} {l : Filter ι} {q : ι → PolynomialQuotient d} {Q : PolynomialQuotient d},
      Filter.Tendsto q l (𝓝 Q) ↔
        ∀ v : momentTests d, Filter.Tendsto (fun i => e (q i) v) l (𝓝 (e Q v))

end

end Specs.FourierAN06.Scales
