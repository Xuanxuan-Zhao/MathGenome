import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Symbols

noncomputable section
namespace FourVolumes.EQ01.C01_07.Spec
open Spatial.Spec Symbols.Spec

variable {n : ℕ}

/-- Coordinate zero is time. -/
def freq (τ : ℝ) (ξ : Space n) : Space (n+1) :=
  WithLp.toLp 2 (Fin.cons τ (fun j => ξ j))

def timeIndex (n : ℕ) : Index (n+1) 2 :=
  ⟨1, Multiset.replicate 1 0, Multiset.card_replicate ..⟩

def spaceIndex (j : Fin n) : Index (n+1) 2 :=
  ⟨2, Multiset.replicate 2 j.succ, Multiset.card_replicate ..⟩

/-- One time derivative minus the sum of pure spatial second derivatives. -/
def heat (n : ℕ) : Coefficients ℝ (n+1) 1 1 2 := by
  classical
  exact fun _ a _ _ => (if a = timeIndex n then 1 else 0) -
    ∑ j : Fin n, if a = spaceIndex j then 1 else 0

def time (n : ℕ) : Space (n+1) → ℝ := EuclideanSpace.proj 0

def heatSymbol (p : Space (n+1)) (τ : ℝ) (ξ : Space n) : ℂ :=
  fullSymbol (heat n) p (freq τ ξ) 0 0

def twoOrders : Prop :=
  ∀ (n : ℕ) (p : Space (n+1)),
    (∀ (τ : ℝ) (ξ : Space n),
      principalSymbol (heat n) p (freq τ ξ) 0 0 = (‖ξ‖ : ℂ)^2) ∧
    (time n p = 0 → RegularLevelAt 2 (time n) p ∧
      ¬ NoncharacteristicLevel (heat n) (time n) p) ∧
    ∀ (τ : ℝ) (ξ : Space n),
      heatSymbol p τ ξ = Complex.I * τ + (‖ξ‖ : ℂ)^2 ∧
      (∀ r : ℝ, heatSymbol p (r^2 * τ) (r • ξ) = (r : ℂ)^2 * heatSymbol p τ ξ) ∧
      (heatSymbol p τ ξ = 0 ↔ τ = 0 ∧ ξ = 0)

end FourVolumes.EQ01.C01_07.Spec
