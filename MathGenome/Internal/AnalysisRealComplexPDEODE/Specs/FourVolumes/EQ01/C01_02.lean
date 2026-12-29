import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Symbols
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.AngularFourier

noncomputable section
open Real MeasureTheory
namespace FourVolumes.EQ01.C01_02.Spec
open Spatial.Spec Symbols.Spec AngularFourier.Spec

def representationType : Prop :=
  ∀ {n N M m : ℕ} (A : Coefficients ℂ n N M m)
    (u : Fin N → SchwartzMap (Space n) ℂ) (x : Space n) (i : Fin M),
    action A (fun y j => u j y) x i = ((2 * π) ^ n)⁻¹ •
      ∫ ξ, Complex.exp ((inner ℝ x ξ : ℂ) * Complex.I) *
        (fullSymbol A x ξ).mulVec (fun j => transform (u j) ξ) i

def multiplierType : Prop :=
  ∀ {n N M m : ℕ} (B : Index n m → Matrix (Fin M) (Fin N) ℂ)
    (u : Fin N → SchwartzMap (Space n) ℂ) (ξ : Space n) (i : Fin M),
    transform (fun y => action (fun _ => B) (fun z j => u j z) y i) ξ =
      (fullSymbol (fun _ => B) 0 ξ).mulVec (fun j => transform (u j) ξ) i

def dConventionType : Prop :=
  ∀ {n N M m : ℕ} (A : Coefficients ℂ n N M m) (x ξ : Space n)
    (u : Space n → Fin N → ℂ),
    let B := fun a : Index n m => Complex.I ^ a.2.val.card • A x a
    action A u x = (∑ a, (B a).mulVec ((Complex.I ^ a.2.val.card)⁻¹ • jet m u x a)) ∧
    fullSymbol A x ξ = ∑ a, (∏ j, (ξ j : ℂ) ^ a.2.val.count j) • B a

def convergenceType : Prop :=
  ∀ {n N : ℕ} (x : Space n) (p : Fin N → Space n → ℂ)
    (u : Fin N → SchwartzMap (Space n) ℂ),
    (∀ j, Continuous (p j)) →
    (∀ j, ∃ (C : ℝ) (k : ℕ), ∀ ξ, ‖p j ξ‖ ≤ C * (1 + ‖ξ‖ ^ k)) →
    Integrable (fun ξ => Complex.exp ((inner ℝ x ξ : ℂ) * Complex.I) *
      ∑ j, p j ξ * transform (u j) ξ)

def sqrtExampleType : Prop :=
  ∀ {n : ℕ} (x : Space n) (u : SchwartzMap (Space n) ℂ),
    Integrable (fun ξ : Space n => Complex.exp ((inner ℝ x ξ : ℂ) * Complex.I) *
      (Real.sqrt (1 + ‖ξ‖ ^ 2) : ℂ) * transform u ξ)

end FourVolumes.EQ01.C01_02.Spec
