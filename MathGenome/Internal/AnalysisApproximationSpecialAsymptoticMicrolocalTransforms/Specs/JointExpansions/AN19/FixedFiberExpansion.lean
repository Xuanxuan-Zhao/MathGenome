import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SymbolStationary
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Complex MeasureTheory Filter
open scoped Real ContDiff
namespace JointExpansions.AN19.FixedFiberExpansion
open JointExpansions.AN15

def Expected.expansion : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {n e : ℕ} (H : Matrix (Fin n) (Fin n) ℝ), H.IsHermitian → H.det ≠ 0 →
  ∀ (A : ℝ → P × (E n × E e) → ℂ) (a : ℕ → P × (E n × E e) → ℂ)
    (S : Set (P × (E n × E e))), IsCompact S →
    (∀ R ≥ 1, ContDiff ℝ ∞ (A R) ∧ tsupport (A R) ⊆ S) →
    (∀ i, ContDiff ℝ ∞ (a i) ∧ tsupport (a i) ⊆ S) →
    (∀ l j : ℕ, ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, ∀ q,
      ‖iteratedFDeriv ℝ j ((R ^ (l : ℝ)) •
        (A R - ∑ i ∈ Finset.range l, (R ^ (-(i : ℝ))) • a i)) q‖ ≤ C) →
    let B := fun (R : ℝ) (p : P) =>
      ((R / (2 * π)) ^ ((n : ℝ) / 2) : ℝ) •
      ∫ z : E n × E e, exp (I * R * ↑(dot z.1 (H.toEuclideanLin z.1)) / 2) * A R (p,z)
    (∀ R ≥ 1, ContDiff ℝ ∞ (B R)) ∧
    ∃ c : ℕ → P → ℂ, (∀ i, ContDiff ℝ ∞ (c i)) ∧
      (∀ p, c 0 p = exp (I * π * ↑(hessianSignature H) / 4) / ↑(Real.sqrt |H.det|) *
        ∫ t : E e, a 0 (p,0,t)) ∧
      ∀ K : Set P, IsCompact K → ∀ l j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ R : ℝ in atTop, ∀ p ∈ K,
          ‖iteratedFDeriv ℝ j (B R - ∑ i ∈ Finset.range l, (R ^ (-(i : ℝ))) • c i) p‖ ≤
            C * R ^ (-(l : ℝ))

end JointExpansions.AN19.FixedFiberExpansion
