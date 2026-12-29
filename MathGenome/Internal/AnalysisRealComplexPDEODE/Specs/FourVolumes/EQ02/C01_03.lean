import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Connected.Basic

open Set Filter
open scoped Topology
noncomputable section
namespace FourVolumes.EQ02.Separation

abbrev Sol (I : Set ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ → ℝ) :=
  ClassicalSolution univ f I x

def prim (a : ℝ → ℝ) (s t : ℝ) := ∫ r in s..t, a r

namespace Types

def branches : Prop :=
  ∀ {T U : Set ℝ} {a b : ℝ → ℝ} {s ξ : ℝ},
  IsOpen T → OrdConnected T → IsOpen U → OrdConnected U →
  ContinuousOn a T → ContinuousOn b U → s ∈ T → ξ ∈ U → b ξ ≠ 0 →
  let B := connectedComponentIn {u ∈ U | b u ≠ 0} ξ
  let H := prim (fun u => (b u)⁻¹) ξ
  let J := connectedComponentIn {t ∈ T | prim a s t ∈ H '' B} s
  let x := fun t => Function.invFunOn H B (prim a s t)
  InjOn H B ∧ IsOpen J ∧
  ClassicalIVP (T ×ˢ B) (fun t u => a t * b u) J x s ξ ∧
  ∀ {I y}, ClassicalIVP (T ×ˢ B) (fun t u => a t * b u) I y s ξ →
    I ⊆ J ∧ EqOn y x I

def equilibrium : Prop :=
  ∀ {T U I : Set ℝ} {a b : ℝ → ℝ} {q : ℝ}, SolutionInterval I → I ⊆ T →
  q ∈ U → b q = 0 →
  ClassicalSolution (T ×ˢ U) (fun t u => a t * b u) I (fun _ => q)

/-- Close either an arriving or a departing arc at its limiting zero. -/
def closeArc : Prop :=
  ∀ {T U I : Set ℝ} {a b x : ℝ → ℝ} {p q : ℝ},
  ContinuousOn a T → ContinuousOn b U → p ∈ T → q ∈ U → b q = 0 →
  ClassicalSolution (T ×ˢ U) (fun t u => a t * b u) I x →
  p ∈ closure I → Tendsto x (𝓝[I] p) (𝓝 q) →
  ∃ y, ClassicalSolution (T ×ˢ U) (fun t u => a t * b u) (insert p I) y ∧
    EqOn y x I ∧ y p = q

def continueConstant : Prop :=
  ∀ {T U I J : Set ℝ} {a b x : ℝ → ℝ} {p q : ℝ},
  ClassicalSolution (T ×ˢ U) (fun t u => a t * b u) I x →
  IsGreatest I p → x p = q → b q = 0 →
  SolutionInterval J → J ⊆ T → IsLeast J p →
  ∃ z, ClassicalSolution (T ×ˢ U) (fun t u => a t * b u) (I ∪ J) z ∧
    EqOn z x I ∧ EqOn z (fun _ => q) J

/-- Join closed arcs with an arbitrary wait, including zero wait. -/
def attach : Prop :=
  ∀ {T U I J : Set ℝ} {a b x y : ℝ → ℝ} {p r q : ℝ},
  OrdConnected T → b q = 0 → p ≤ r →
  ClassicalSolution (T ×ˢ U) (fun t u => a t * b u) I x →
  ClassicalSolution (T ×ˢ U) (fun t u => a t * b u) J y →
  IsGreatest I p → IsLeast J r → x p = q → y r = q →
  ∃ z, ClassicalSolution (T ×ˢ U) (fun t u => a t * b u) (I ∪ Icc p r ∪ J) z ∧
    EqOn z x I ∧ EqOn z (fun _ => q) (Icc p r) ∧ EqOn z y J

def logistic : Prop :=
  ∀ {r K : ℝ}, 0 < r → 0 < K → ∀ s ξ : ℝ,
  let f := fun (_ : ℝ) (u : ℝ) => r * u * (1 - u / K)
  let D := fun t => ξ + (K - ξ) * Real.exp (-r * (t - s))
  let J := connectedComponentIn {t | D t ≠ 0} s
  let x := fun t => K * ξ / D t
  Sol univ f (fun _ => 0) ∧ Sol univ f (fun _ => K) ∧
  ClassicalIVP univ f J x s ξ ∧
  ∀ {I y}, ClassicalIVP univ f I y s ξ → I ⊆ J ∧ EqOn y x I

def exponential : Prop :=
  ∀ r s ξ : ℝ, let f := fun (_ : ℝ) (u : ℝ) => r * u
  let x := fun t => ξ * Real.exp (r * (t - s))
  ClassicalIVP univ f univ x s ξ ∧
  ∀ {I y}, ClassicalIVP univ f I y s ξ → EqOn y x I

def bernoulli : Prop :=
  ∀ {I : Set ℝ} {a b : ℝ → ℝ} {γ : ℝ}, ContinuousOn a I → ContinuousOn b I → γ ≠ 1 →
  let F := fun t u => a t * u + b t * u ^ γ
  let G := fun t z => (1 - γ) * (a t * z + b t)
  (∀ x : ℝ → ℝ, Sol I F x → (∀ t ∈ I, 0 < x t) →
    let z := fun t => x t ^ (1 - γ)
    Sol I G z ∧ ∀ t ∈ I, 0 < z t ∧ z t ^ (1 - γ)⁻¹ = x t) ∧
  (∀ z : ℝ → ℝ, Sol I G z → (∀ t ∈ I, 0 < z t) →
    let x := fun t => z t ^ (1 - γ)⁻¹
    Sol I F x ∧ ∀ t ∈ I, 0 < x t ∧ x t ^ (1 - γ) = z t)

def riccati : Prop :=
  ∀ {I : Set ℝ} {a b c u : ℝ → ℝ}, ContinuousOn a I → ContinuousOn b I → ContinuousOn c I →
  let F := fun t x => a t + b t * x + c t * x ^ 2
  let G := fun t v => -(b t + 2 * c t * u t) * v - c t
  Sol I F u →
  (∀ x, Sol I F x → EqOn x u I ∨
    (∀ t ∈ I, x t ≠ u t) ∧ Sol I G (fun t => 1 / (x t - u t)) ∧
    ∀ t ∈ I, u t + 1 / (1 / (x t - u t)) = x t) ∧
  (∀ v, Sol I G v → (∀ t ∈ I, v t ≠ 0) →
    let x := fun t => u t + 1 / v t
    Sol I F x ∧ ∀ t ∈ I, x t ≠ u t ∧ 1 / (x t - u t) = v t)

def factor : Prop :=
  ∀ {I : Set ℝ} {A B z : ℝ → ℝ} {s : ℝ}, ContinuousOn A I → ContinuousOn B I →
  s ∈ I → Sol I (fun t x => A t * x + B t) z →
  let m := fun t => Real.exp (-prim A s t)
  ∀ t ∈ I, HasDerivWithinAt (fun r => m r * z r) (m t * B t) I t ∧
    z t = (z s + prim (fun r => m r * B r) s t) / m t

end Types
end FourVolumes.EQ02.Separation
