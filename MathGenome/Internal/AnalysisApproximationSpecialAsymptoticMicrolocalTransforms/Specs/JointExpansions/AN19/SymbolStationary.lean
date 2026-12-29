import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C03_QUADRATIC_STATIONARY
import Mathlib.Analysis.Calculus.Deriv.Basic

noncomputable section
open Complex MeasureTheory
open scoped Real ContDiff
namespace JointExpansions.AN19.SymbolStationary
open JointExpansions.AN15

/-- S indexes the parameters including radius. Directions can translate any chart
coordinate on a small interval or scale R to R exp(t) (radial = true).
Intervals allow right derivatives at R = 1. -/
structure Chart (S D : Type) where
  R : S → ℝ
  lower : ∀ s, 1 ≤ R s
  radial : D → Bool
  path : D → S → ℝ → S
  interval : D → S → Set ℝ
  start : ∀ i s, path i s 0 = s
  mem : ∀ i s, 0 ∈ interval i s
  convex : ∀ i s, Convex ℝ (interval i s)
  speed : ∀ i s t, t ∈ interval i s →
    HasDerivWithinAt (fun u => R (path i s u))
      (if radial i then R (path i s t) else 0) (interval i s) t

variable {S D : Type} {d : ℕ}

def Jets (c : Chart S D) (f : List D → S → ℂ) : Prop :=
  ∀ w i s t, t ∈ c.interval i s →
    HasDerivWithinAt (fun u => f w (c.path i s u)) (f (i :: w) (c.path i s t))
      (c.interval i s) t

structure Amplitude (c : Chart S D) (K : Set (E d))
    (b : List D → S → E d → ℂ) : Prop where
  compact : IsCompact K
  smooth : ∀ w s, ContDiff ℝ ∞ (b w s)
  supp : ∀ w s, tsupport (b w s) ⊆ K
  bounds : ∀ w m, ∃ B : ℝ, 0 ≤ B ∧ ∀ s i, i ≤ m → ∀ x ∈ K,
    ‖iteratedFDeriv ℝ i (b w s) x‖ ≤ B
  jets : ∀ x, Jets c (fun w s => b w s x)

/-- Jets of the Taylor error along v(t) = v exp(-t). -/
def Expected.multiplier : Prop :=
  ∀ L : ℕ, ∃ f : ℕ → ℝ → ℂ,
    (∀ v : ℝ, f 0 v = exp (-I * v) -
      ∑ k ∈ Finset.range L, (-I * (v : ℂ)) ^ k / k.factorial) ∧
    (∀ j v, HasDerivAt (fun t : ℝ => f j (v * Real.exp (-t))) (f (j+1) v) 0) ∧
    ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, ‖f j v‖ ≤ C * |v| ^ L * (1 + |v|) ^ j

def Expected.uniformMoments : Prop :=
  ∀ {S D : Type} {d : ℕ} {c : Chart S D} {K : Set (E d)}
    {b : List D → S → E d → ℂ}, Amplitude c K b →
    ∀ w k, ∃ C : ℝ, ∀ s, Integrable (fun ξ => ‖ξ‖ ^ (k : ℕ) * ‖fourier (b w s) ξ‖) ∧
      (∫ ξ, ‖ξ‖ ^ k * ‖fourier (b w s) ξ‖) ≤ C

def Expected.expansion : Prop :=
  ∀ {S D : Type} {d : ℕ} {c : Chart S D} {K : Set (E d)}
    {b : List D → S → E d → ℂ}, Amplitude c K b →
  ∀ H : Matrix (Fin d) (Fin d) ℝ, H.IsHermitian → H.det ≠ 0 →
  ∀ L : ℕ, ∃ r : List D → S → ℂ, Jets c r ∧
    (∀ w, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, ‖r w s‖ ≤ C * (c.R s ^ L)⁻¹) ∧
    ∀ s, (∫ y, exp (I * c.R s * ↑(dot y (H.toEuclideanLin y)) / 2) * b [] s y) =
    (↑((2 * π / c.R s) ^ ((d : ℝ) / 2) : ℝ) *
      exp (I * π * ↑(hessianSignature H) / 4) / ↑(Real.sqrt |H.det|)) *
    ((∑ j ∈ Finset.range L, (I / 2) ^ j / (j.factorial * (c.R s : ℂ) ^ j) *
       quadraticOpIterate H j (b [] s) 0) + r [] s)

end JointExpansions.AN19.SymbolStationary
