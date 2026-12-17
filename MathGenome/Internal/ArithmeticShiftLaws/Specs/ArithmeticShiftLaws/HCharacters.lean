import Mathlib.NumberTheory.LSeries.DirichletContinuation

open Complex DirichletCharacter Filter
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.HCharacters.Spec

def dirichletSeries : Prop :=
  ∀ {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) {s : ℂ}, 1 < s.re →
    Summable (fun n : ℕ ↦ ‖χ n * (n : ℂ) ^ (-s)‖) ∧
    HasSum (fun n : ℕ ↦ χ n * (n : ℂ) ^ (-s)) (LFunction χ s)

def eulerProduct : Prop :=
  ∀ {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) {s : ℂ}, 1 < s.re →
    Summable (fun p : Nat.Primes ↦ ‖-Complex.log (1 - χ p * (p : ℂ) ^ (-s))‖) ∧
    HasProd (fun p : Nat.Primes ↦ (1 - χ p * (p : ℂ) ^ (-s))⁻¹) (LFunction χ s)

def negativeLogDerivative : Prop :=
  ∀ {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) {s : ℂ}, 1 < s.re →
    Summable (fun n : ℕ ↦ ‖χ n * (ArithmeticFunction.vonMangoldt n : ℂ) *
      (n : ℂ) ^ (-s)‖) ∧
    HasSum (fun n : ℕ ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s))
      (-deriv (LFunction χ) s / LFunction χ s)

def analyticContinuation : Prop :=
  ∀ {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) {s : ℂ},
    (χ ≠ 1 ∨ s ≠ 1) → AnalyticAt ℂ (LFunction χ) s

def principalFactor : Prop :=
  ∀ {Q : ℕ} [NeZero Q] {s : ℂ}, s ≠ 1 →
    LFunction (1 : DirichletCharacter ℂ Q) s =
      riemannZeta s * ∏ p ∈ Q.primeFactors, (1 - (p : ℂ) ^ (-s))

def principalSimplePole : Prop :=
  ∀ (Q : ℕ) [NeZero Q],
    let residue : ℂ := ∏ p ∈ Q.primeFactors, (1 - (p : ℂ)⁻¹)
    residue ≠ 0 ∧
      AnalyticAt ℂ (Function.update
        (fun s ↦ (s - 1) * LFunction (1 : DirichletCharacter ℂ Q) s) 1 residue) 1 ∧
      Tendsto (fun s ↦ (s - 1) * LFunction (1 : DirichletCharacter ℂ Q) s)
        (𝓝[≠] 1) (𝓝 residue)

def boundaryNonvanishing : Prop :=
  ∀ {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) {s : ℂ},
    (χ ≠ 1 ∨ s ≠ 1) → 1 ≤ s.re → LFunction χ s ≠ 0

end ArithmeticShiftLaws.HCharacters.Spec
