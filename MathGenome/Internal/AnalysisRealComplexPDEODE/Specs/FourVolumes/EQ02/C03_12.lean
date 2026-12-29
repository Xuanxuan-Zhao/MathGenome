import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.TopologicalFlow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs

open Set Filter Topology D13Unified
noncomputable section
namespace FourVolumes.EQ02.CrossingTypes
universe u v

def orbits : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : AutonomousODE E), TwoSidedLocalUniqueness F.toODE.domain F.toODE.eval →
    ∀ I x J y, MaximalClassicalSolution F.toODE.domain F.toODE.eval I x →
      MaximalClassicalSolution F.toODE.domain F.toODE.eval J y →
      ∀ a ∈ I, ∀ b ∈ J, x a = y b →
        SameCurve {t | a+t ∈ I} (fun t => x (a+t)) {t | b+t ∈ J} (fun t => y (b+t))

def integral : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {D : Set E} {f : E → E} {H : E → V},
    IsOpen D → ContinuousOn f D →
    TwoSidedLocalUniqueness (univ ×ˢ D) (fun _ => f) → ContDiffOn ℝ 1 H D →
    ((∀ y ∈ D, fderiv ℝ H y (f y) = 0) ↔
      ∀ I x, MaximalClassicalSolution (univ ×ˢ D) (fun _ => f) I x →
        ∀ s ∈ I, ∀ t ∈ I, H (x s) = H (x t))

def crossing : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : AutonomousODE E), TwoSidedLocalUniqueness F.toODE.domain F.toODE.eval →
    ∀ (k : WithTop ℕ∞), 1 ≤ k → ∀ S : E → ℝ, ContDiffOn ℝ k S F.domain →
    ContDiffOn ℝ k (fun p : E × ℝ => autonomousTimeMap F p.2 p.1)
      {p | p.1 ∈ autonomousSurvivors F p.2} →
    ∀ x T, x ∈ autonomousSurvivors F T →
    let z := autonomousTimeMap F T x
    S z = 0 → fderiv ℝ S z (F.toODE.eval T z) ≠ 0 →
    ∃ τ : E → ℝ, τ x = T ∧
      (∃ U ∈ 𝓝 x, ∃ W ∈ 𝓝 T, ContDiffOn ℝ k τ U ∧
        ∀ y ∈ U, τ y ∈ W ∧ ∀ t ∈ W, y ∈ autonomousSurvivors F t ∧
          (S (autonomousTimeMap F t y) = 0 ↔ τ y = t)) ∧
      ∀ v, fderiv ℝ τ x v =
        -fderiv ℝ S z (fderiv ℝ (autonomousTimeMap F T) x v) /
          fderiv ℝ S z (F.toODE.eval T z)

def rotation : Prop :=
  let r := fun (t : ℝ) (p : ℝ × ℝ) =>
    (p.1 * Real.cos t - p.2 * Real.sin t, p.1 * Real.sin t + p.2 * Real.cos t)
  let x : ℝ × ℝ := (1,0)
  (∀ p, r 0 p = p) ∧ (∀ t p, HasDerivAt (fun s => r s p) (-(r t p).2,(r t p).1) t) ∧
  0 < Real.pi ∧ Real.pi < 2 * Real.pi ∧
  ∀ T ∈ ({Real.pi, 2 * Real.pi} : Set ℝ),
    (r T x).2 = 0 ∧ (r T x).1 ≠ 0 ∧
    ∃ τ : ℝ × ℝ → ℝ, τ x = T ∧ ∃ U ∈ 𝓝 x, ∃ W ∈ 𝓝 T,
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) τ U ∧
      ∀ y ∈ U, τ y ∈ W ∧ ∀ t ∈ W, (r t y).2 = 0 ↔ τ y = t

end FourVolumes.EQ02.CrossingTypes
