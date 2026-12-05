import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.RieszTransforms

noncomputable section

open MeasureTheory
open scoped LineDeriv Laplacian

namespace Specs.FourierAN06.Testing.HessianEstimate

open P102.Specs.U3 (Euclidean Test)
open P102.Specs.U3.Riesz (F2 L2)
open P102.U2.CZLpData (Exponent)
open Specs.FourierAN06.Testing.RieszTransforms (rieszL2Value)

/-- The ordinary mixed partial derivative in the Euclidean coordinate directions,
bundled as a Schwartz function. -/
abbrev hessianEntry {d : ℕ} (i j : Fin d) (u : Test d) : Test d :=
  ∂_{P102.U3.coordinateVector i} (∂_{P102.U3.coordinateVector j} u)

def composedMultiplier : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (i j : Fin d) (f : L2 d),
    (F2 d (rieszL2Value i (rieszL2Value j f)) : Euclidean d → ℂ) =ᵐ[volume]
      fun ξ => (-(ξ i : ℂ) * (ξ j : ℂ) / (‖ξ‖ : ℂ) ^ 2) * F2 d f ξ

def l2Identity : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (i j : Fin d) (u : Test d),
    (hessianEntry i j u).toLp 2 = rieszL2Value i (rieszL2Value j ((-Δ u).toLp 2))

/-- Corollary AN06-C05-12, with one constant for all coordinate pairs. -/
def estimate : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ p : Exponent, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (i j : Fin d) (u : Test d),
      ‖(hessianEntry i j u).toLp p.val‖ ≤ C * ‖(Δ u).toLp p.val‖

end Specs.FourierAN06.Testing.HessianEstimate
