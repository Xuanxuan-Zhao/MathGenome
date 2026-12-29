import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.Backprojection
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.OffsetFilter
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C05_02
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

noncomputable section
open MeasureTheory Complex JointExpansions.AN19
namespace JointExpansions.AN16.C05_04
variable {n : ℕ}

def filtered (f : SchwartzMap (E n) ℂ) (w : Direction n) :=
  OffsetFilter.Expected.filteredIntegral ((n-1 : ℕ) : ℝ) (R f w)

def kernel (f : SchwartzMap (E n) ℂ) (m k : ℕ) (w : Direction n) (s r : ℝ) :=
  exp (I * ↑(s*r)) * ((I * ↑r)^k * (↑(|r|^m) * AN19.fourier f (r • w.val)))

def partials : List (Fin n) → (E n → ℂ) → E n → ℂ
  | [], g => g
  | j :: l, g => fun x => fderiv ℝ (partials l g) x (EuclideanSpace.single j 1)

def symbol (l : List (Fin n)) (ξ : E n) :=
  (l.map (fun j => I * (ξ j : ℂ))).prod

def Expected.offset : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (f : SchwartzMap (E n) ℂ) (k : ℕ),
    (∃ B : ℝ → ℝ, Integrable B ∧ ∀ w s r, ‖kernel f (n-1) k w s r‖ ≤ B r) ∧
    (∀ w s, Integrable (kernel f (n-1) k w s) ∧
      iteratedDeriv k (filtered f w) s =
        (2 * (Real.pi : ℂ))⁻¹ * ∫ r, kernel f (n-1) k w s r) ∧
    (∃ C : ℝ, ∀ w s, ‖iteratedDeriv k (filtered f w) s‖ ≤ C)

def Expected.inverse : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (f : SchwartzMap (E n) ℂ) (x : E n),
    Integrable (fun w : Direction n => filtered f w (dot x w.val)) (surfaceMeasure n) ∧
    f x = (2 * (2 * (Real.pi : ℂ))^(n-1))⁻¹ * backprojection (filtered f) x ∧
    ∀ l : List (Fin n),
      let G := fun (w : Direction n) (r : ℝ) =>
        symbol l (r • w.val) * kernel f (n-1) 0 w (dot x w.val) r
      (∀ w, Integrable (G w)) ∧
      Integrable (fun w => ∫ r, G w r) (surfaceMeasure n) ∧
      partials l (backprojection (filtered f)) x =
        (2 * (Real.pi : ℂ))⁻¹ * ∫ w, ∫ r, G w r ∂volume ∂surfaceMeasure n ∧
      partials l f x = (2 * (2 * (Real.pi : ℂ))^(n-1))⁻¹ *
        partials l (backprojection (filtered f)) x

def Expected.planar : Prop :=
  ∀ (f : SchwartzMap (E 2) ℂ) (x : E 2),
    f x = (4 * (Real.pi : ℂ))⁻¹ * backprojection (filtered f) x

def Expected.odd : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → Odd n → ∀ (f : SchwartzMap (E n) ℂ) (w : Direction n) (s : ℝ),
    filtered f w s = (-1 : ℂ)^((n-1)/2) * iteratedDeriv (n-1) (R f w) s

end JointExpansions.AN16.C05_04
