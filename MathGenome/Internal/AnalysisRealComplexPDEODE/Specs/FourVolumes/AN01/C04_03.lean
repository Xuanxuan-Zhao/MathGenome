import Mathlib.Analysis.Calculus.Deriv.Basic

open Set

/-- AN01-C04-03, intermediate value property of real derivatives. -/
def Specs.FourVolumes.AN01.derivIntermediateValue : Prop :=
  ∀ (f : ℝ → ℝ) (I : Set ℝ), IsOpen I → OrdConnected I → DifferentiableOn ℝ f I →
    ∀ u v : ℝ, u ∈ I → v ∈ I → u < v →
      ∀ m : ℝ, ((deriv f u < m ∧ m < deriv f v) ∨ (deriv f v < m ∧ m < deriv f u)) →
        ∃ c ∈ Ioo u v, deriv f c = m
