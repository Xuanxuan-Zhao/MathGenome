import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D04_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.SchwartzFrechet

open ExpandedFA.PartIV.Periodic JointAnalysis.AN07 P102.Specs.U3
open Specs.JointAnalysis.AN11.Schwartz
namespace JointAnalysis.AN11.ExpansionSpec
noncomputable section

abbrev Pair (a b : ℕ) := Lattice a × Lattice b

def weight {a b : ℕ} (p : Pair a b) := 1 + frequencyNorm p.1 + frequencyNorm p.2

def Series {d : ℕ} {ι : Type} (φ : Test d) (t : ι → Test d) : Prop :=
  HasSum t φ ∧ ∀ q : Seminorm ℂ (Test d), Continuous q → Summable (fun i => q (t i))

def Factor {d : ℕ} (f : Pair d d → Test d)
    (u : Pair d d → Test d →ₗ[ℂ] ℂ) : Prop :=
  (∀ q : Seminorm ℂ (Test d), Continuous q → ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧
    ∀ i, q (f i) ≤ C * weight i ^ m) ∧
  ∀ x, Series x (fun i => u i x • f i)

def statement : Prop :=
  ∀ a b : ℕ, ∃ (f : Pair a a → Test a) (g : Pair b b → Test b)
    (u : Pair a a → Test a →ₗ[ℂ] ℂ) (v : Pair b b → Test b →ₗ[ℂ] ℂ)
    (c : Pair a b × Pair a b → Test (a+b) →ₗ[ℂ] ℂ)
    (t : Pair a b × Pair a b → Test (a+b)),
    Factor f u ∧ Factor g v ∧
    (∀ i z, t i z = f (i.1.1,i.2.1) (splitCoords a b z).1 *
      g (i.1.2,i.2.2) (splitCoords a b z).2) ∧
    (∀ (x : Test a) (y : Test b) (φ : Test (a+b)),
      (∀ z, φ z = x (splitCoords a b z).1 * y (splitCoords a b z).2) →
      ∀ i, c i φ = u (i.1.1,i.2.1) x * v (i.1.2,i.2.2) y) ∧
    (∀ M N : ℕ, ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ φ i,
      ‖c i φ‖ ≤ C * pValue m m φ / weight i.1 ^ M / weight i.2 ^ N) ∧
    (∀ φ, Series φ (fun i => c i φ • t i)) ∧
    Dense (Submodule.span ℂ (Set.range t) : Set (Test (a+b)))
end
end JointAnalysis.AN11.ExpansionSpec
