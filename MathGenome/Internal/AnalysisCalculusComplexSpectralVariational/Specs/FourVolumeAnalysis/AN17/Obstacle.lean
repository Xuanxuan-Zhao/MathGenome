import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Sobolev
import MathGenome.Internal.VariationalMethods.Specs.VariationalNotes.Flux.ObstacleMinimizer
import MathGenome.Internal.VariationalMethods.VariationalNotes.Sobolev.SlabPoincare

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.Obstacle.Spec

def ScalarType := ∀ {d : ℕ} (Ω : Opens (Domain d)) (p : Exponent),
  W1pZero Ω 1 p →L[ℝ] P102.U4.DomainLp ℝ Ω p.ennreal

def scalar : ScalarType := fun Ω p =>
  (coordinateLp Ω p (0 : Fin 1)).comp ((value Ω 1 p).comp (zeroSubmodule Ω 1 p).subtypeL)

def FeasibleType := ∀ {d : ℕ} (Ω : Opens (Domain d)) (p : Exponent),
  W1pZero Ω 1 p → Set (W1pZero Ω 1 p)

def feasible : FeasibleType := fun Ω p ψ =>
  {v | ∀ᵐ x ∂domainMeasure Ω, scalar Ω p ψ x ≤ scalar Ω p v x}

def Geometry : Prop :=
  ∀ {d : ℕ} (Ω : Opens (Domain d)) (p : Exponent) (ψ : W1pZero Ω 1 p),
    Continuous (fun v => Lp.posPart (scalar Ω p ψ - scalar Ω p v)) ∧
    (feasible Ω p ψ).Nonempty ∧ IsClosed (feasible Ω p ψ) ∧ Convex ℝ (feasible Ω p ψ)

def Criterion : Prop :=
  ∀ {d : ℕ} (Ω : Opens (Domain d)) (p : Exponent) (ψ u : W1pZero Ω 1 p),
    u ∈ feasible Ω p ψ → ∀ L : W1pZero Ω 1 p →L[ℝ] ℝ,
    ((∀ v ∈ feasible Ω p ψ, 0 ≤ L (v - u)) ↔
      (∀ φ, (∀ᵐ x ∂domainMeasure Ω, 0 ≤ scalar Ω p φ x) → 0 ≤ L φ) ∧ L (u - ψ) = 0)

def gradTwo {d : ℕ} (Ω : Opens (Domain d)) :
    H1Zero Ω 1 →L[ℝ] Lp (Gradient 1 d) 2 (domainMeasure Ω) :=
  let h : Exponent.two.ennreal = 2 := by norm_num [Exponent.two, Exponent.ennreal]
  let e : GradientLp Ω 1 Exponent.two ≃ₗᵢ[ℝ] Lp (Gradient 1 d) 2 (domainMeasure Ω) :=
    lpExponentEquiv (domainMeasure Ω) h
  e.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((gradient Ω 1 Exponent.two).comp (zeroSubmodule Ω 1 Exponent.two).subtypeL)

def LaplacianType := ∀ {d : ℕ} (Ω : Opens (Domain d)),
  H1Zero Ω 1 → (H1Zero Ω 1 →L[ℝ] ℝ)

def negLaplacian : LaplacianType := fun Ω u =>
  (innerSL ℝ (gradTwo Ω u)).comp (gradTwo Ω)

def HilbertMatch : Prop :=
  ∀ {d : ℕ} (Ω : Opens (Domain d)),
    (∀ ψ, feasible Ω Exponent.two ψ = Flux.obstacleSet Ω (Flux.scalarValue Ω ψ)) ∧
    (∀ u v, negLaplacian Ω u v = Flux.dirichletPairing Ω u v) ∧
    (∀ (f : H1Zero Ω 1 →L[ℝ] ℝ) u,
      negLaplacian Ω u u / 2 - f u = Flux.dirichletEnergy Ω f u)

end FourVolumeAnalysis.AN17.Obstacle.Spec
