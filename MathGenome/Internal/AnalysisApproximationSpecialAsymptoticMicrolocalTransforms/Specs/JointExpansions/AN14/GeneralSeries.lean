import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.SeriesData

noncomputable section
namespace JointExpansions.AN14
open FormalMultilinearSeries Filter Topology

variable {p q : ℕ}

def generalCoeff (a : Fin p → ℂ) (b : Fin q → ℂ) (n : ℕ) : ℂ :=
  (∏ i, rising (a i) n) / ((n.factorial : ℂ) * ∏ j, rising (b j) n)

def generalSeries (a : Fin p → ℂ) (b : Fin q → ℂ) (z : ℂ) : ℂ :=
  ∑' n, generalCoeff a b n * z ^ n

def eulerCoeff (u : ℕ → ℂ) (n : ℕ) : ℂ := n * u n

def parameters (a : Fin p → ℂ) : Multiset ℂ := Finset.univ.val.map a

namespace Expected
def generalCoeffType := ∀ {p q : ℕ}, (Fin p → ℂ) → (Fin q → ℂ) → ℕ → ℂ
def generalSeriesType := ∀ {p q : ℕ}, (Fin p → ℂ) → (Fin q → ℂ) → ℂ → ℂ
def eulerCoeffType := (ℕ → ℂ) → ℕ → ℂ
def parametersType := ∀ {p : ℕ}, (Fin p → ℂ) → Multiset ℂ

def regularization : Prop :=
  ∀ {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ), (∀ j, allowed (b j)) →
    ∀ n, generalCoeff a b n = (∏ j, Complex.Gamma (b j)) *
      Complex.regularizedHGFunCoeff (parameters a) (parameters b) n

def termination : Prop :=
  ∀ {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (i : Fin p) (m : ℕ),
    a i = -↑m → (∀ n > m, generalCoeff a b n = 0) ∧
      ∀ z, HasSum (fun n => generalCoeff a b n * z ^ n)
        (∑ n ∈ Finset.range (m+1), generalCoeff a b n * z ^ n)

def entire : Prop :=
  ∀ {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ), (∀ j, allowed (b j)) → p ≤ q →
    (ofScalars ℂ (generalCoeff a b)).radius = ⊤ ∧
    AnalyticOnNhd ℂ (generalSeries a b) Set.univ ∧
    ∀ z, HasSum (fun n => generalCoeff a b n * z ^ n) (generalSeries a b z)

def radiusOne : Prop :=
  ∀ {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ), (∀ i, allowed (a i)) →
    (∀ j, allowed (b j)) → p = q + 1 → (ofScalars ℂ (generalCoeff a b)).radius = 1

def radiusZero : Prop :=
  ∀ {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ), (∀ i, allowed (a i)) →
    (∀ j, allowed (b j)) → q + 1 < p → (ofScalars ℂ (generalCoeff a b)).radius = 0 ∧
    ∀ z : ℂ, z ≠ 0 → ¬ Tendsto (fun n => generalCoeff a b n * z ^ n) atTop (𝓝 0)

def atZero : Prop :=
  ∀ {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ),
    HasSum (fun n => generalCoeff a b n * (0 : ℂ) ^ n) 1
end Expected
end JointExpansions.AN14
