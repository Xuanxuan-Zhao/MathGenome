import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Matrix.Basic

open MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace IndexGeometry.GEO12.ActionVariation
variable {n : ℕ}
local notation "E" => Fin n → ℝ
variable (G : ℝ × (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (U : ℝ × (Fin n → ℝ) → ℝ)

def lagrangian (s : ℝ) (q v : E) : ℝ :=
  (∑ i, ∑ j, G (s,q) i j * v i * v j) / 2 + U (s,q)

def momentum (s : ℝ) (q v : E) (i : Fin n) : ℝ :=
  ∑ j, G (s,q) i j * v j

def force (s : ℝ) (q v : E) (i : Fin n) : ℝ :=
  fderiv ℝ (fun y => lagrangian G U s y v) q (Pi.single i 1)

def WeakVariation : Prop :=
  ∀ (n : ℕ) (l r : ℝ) (O : Set (Fin n → ℝ))
    (G : ℝ × (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ × (Fin n → ℝ) → ℝ) (q : ℝ → Fin n → ℝ),
    l < r → IsOpen O →
    (∀ x ∈ Icc l r ×ˢ O, ∀ i j, G x i j = G x j i) →
    (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (Icc l r ×ˢ O)) →
    ContDiffOn ℝ ∞ U (Icc l r ×ˢ O) →
    AbsolutelyContinuousOnInterval q l r → MapsTo q (Icc l r) O →
    MemLp (deriv q) 2 (volume.restrict (Icc l r)) →
    (∀ d : ℝ → Fin n → ℝ, AbsolutelyContinuousOnInterval d l r →
      MapsTo d (Icc l r) O → d l = q l → d r = q r →
      MemLp (deriv d) 2 (volume.restrict (Icc l r)) →
      (∫ s in Icc l r, lagrangian G U s (q s) (deriv q s)) ≤
      ∫ s in Icc l r, lagrangian G U s (d s) (deriv d s)) →
    ∀ i : Fin n,
      MemLp (fun s => momentum G s (q s) (deriv q s) i) 2 (volume.restrict (Icc l r)) ∧
      IntervalIntegrable (fun s => force G U s (q s) (deriv q s) i) volume l r ∧
      ∀ z : ℝ → ℝ, AbsolutelyContinuousOnInterval z l r → z l = 0 → z r = 0 →
        MemLp (deriv z) 2 (volume.restrict (Icc l r)) →
        (∫ s in l..r, momentum G s (q s) (deriv q s) i * deriv z s) +
        (∫ s in l..r, force G U s (q s) (deriv q s) i * z s) = 0
end IndexGeometry.GEO12.ActionVariation
