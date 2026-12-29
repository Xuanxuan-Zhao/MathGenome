import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.PhaseChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
namespace FourVolumes.EQ01.C01_05.Spec
open Spatial.Spec Symbols.Spec Filter Topology
variable {n N m : ℕ}

def Intrinsic : Prop :=
  ∀ {n N m : ℕ} {K : Type} [RCLike K] (A : Coefficients K n N N m)
    (p : Space n) (φ : Space n → ℝ), RegularLevelAt m φ p →
    (NoncharacteristicLevel A φ p ↔
      IntrinsicNoncharacteristic A p (LinearMap.ker (fderiv ℝ φ p).toLinearMap)) ∧
    ∀ ψ, RegularLevelAt m ψ p → (∀ᶠ x in 𝓝 p, φ x = 0 ↔ ψ x = 0) →
      (NoncharacteristicLevel A φ p ↔ NoncharacteristicLevel A ψ p)

def transverse (m : ℕ) (i : Fin n) : Index n m := ⟨Fin.last m, Sym.replicate m i⟩

def normal (A : Coefficients ℂ n N N m) (p e : Space n) :=
  (Complex.I ^ m)⁻¹ • principalSymbol A p e

def Flatten : Prop :=
  ∀ {n N m : ℕ} (A : Coefficients ℂ n N N m) (p : Space n) (φ : Space n → ℝ),
    RegularLevelAt m φ p →
    ∃ (i : Fin n) (κ ι : Space n → Space n) (B : Coefficients ℂ n N N m),
      (∀ x, κ x i = φ x) ∧ ContDiffAt ℝ (↑(max m 1)) κ p ∧
      ContDiffAt ℝ (↑(max m 1)) ι (κ p) ∧
      (∀ᶠ x in 𝓝 p, ι (κ x) = x) ∧ (∀ᶠ y in 𝓝 (κ p), κ (ι y) = y) ∧
      B (κ p) (transverse m i) = normal A p (gradient φ p) ∧
      (∀ a : Index n m, a ≠ transverse m i → a.2.val.count i < m) ∧
      ∀ u : Space n → Fin N → ℂ, (∀ j, ContDiffAt ℝ m (fun y => u y j) (κ p)) →
        action A (u ∘ κ) p = (normal A p (gradient φ p)).mulVec (jet m u (κ p) (transverse m i)) +
          ∑ a ∈ Finset.univ.erase (transverse m i), (B (κ p) a).mulVec (jet m u (κ p) a)

def Solve : Prop :=
  ∀ {n N m : ℕ} (A : Coefficients ℂ n N N m) (p e : Space n),
    (Noncharacteristic A p e → ∀ f r : Fin N → ℂ, ∃! v, (normal A p e).mulVec v + r = f) ∧
    (¬ Noncharacteristic A p e → ∃ v w, v ≠ w ∧ (normal A p e).mulVec v = (normal A p e).mulVec w)

def Algebraic : Prop :=
  ∀ {n N : ℕ} (A : Coefficients ℂ n N N 0) (p e : Space n) (u : Space n → Fin N → ℂ),
    action A u p = (normal A p e).mulVec (u p)

def Roots : Prop :=
  ∀ {n m : ℕ} {K : Type} [RCLike K] (A : Coefficients K n 1 1 m) (p e η : Space n),
    (∀ c τ : ℝ, characteristicValue A p e (η + c • e) τ =
      characteristicValue A p e η (τ + c)) ∧
    (Noncharacteristic A p e → ∃ P : Polynomial ℂ, P.natDegree = m ∧
      P.coeff m = (Complex.I ^ m)⁻¹ * principalSymbol A p e 0 0 ∧
      ∀ τ : ℝ, P.eval (τ : ℂ) = characteristicValue A p e η τ)

/-- A positive direction and a negative definite hyperplane express Lorentz signature. -/
def Quadratic : Prop :=
  ∀ {n : ℕ} {K : Type} [RCLike K] (A : Coefficients K n 1 1 2) (p e : Space n)
    (B : Space n →ₗ[ℝ] Space n →ₗ[ℝ] ℝ) (t : Space n →ₗ[ℝ] ℝ),
    (∀ ξ, (Complex.I ^ 2)⁻¹ * principalSymbol A p ξ 0 0 = (B ξ ξ : ℂ)) →
    (∀ ξ, ξ ≠ 0 → t ξ = 0 → B ξ ξ < 0) → 0 < B e e → StrictlyHyperbolic A p e

def Nonuniform : Prop :=
  (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ ξ : ℝ, ξ ≠ 0 → 0 < x * ξ^2) ∧
  ∀ c : ℝ, 0 < c → ∃ x ∈ Set.Ioo (0 : ℝ) 1, x * (1 : ℝ)^2 < c
end FourVolumes.EQ01.C01_05.Spec
