import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C06.JordanRegions

/-! R057-D04-177. Index n represents j = n+1. -/
noncomputable section
open Set Specs.D04.C06.DarbouxIntegral.Model Specs.D04.C06.NullCovers.Model
  Specs.D04.C06.JordanRegions.Model
namespace NotesR057.D04.U177.JordanExample

def a (n : ℕ) : ℝ := (1/4 : ℝ)^(n+1)
def S : Set ℝ := ⋃ n, Icc (a n) (2 * a n)
def T : Set ℝ := Icc 0 1 \ S
def endpoints : Set ℝ := insert 0 (range a ∪ range (fun n => 2 * a n))

/-- Relative frontier in the closed unit interval, expressed in real coordinates. -/
def boundary (U : Set ℝ) := Icc (0 : ℝ) 1 ∩ closure U ∩ closure (Icc 0 1 \ U)

def finiteIntervals (U : Set ℝ) : Prop :=
  ∃ (n : ℕ) (I : Fin n → Set ℝ), (∀ i, (I i).OrdConnected) ∧ U = ⋃ i, I i

def statement : Prop :=
  Disjoint S T ∧ S ∪ T = Icc 0 1 ∧
  boundary S = endpoints ∧ boundary T = endpoints ∧
  frontier S = endpoints ∧ frontier T = insert 1 endpoints ∧
  ContentZero (scalarPoint '' endpoints) ∧
  ContentZero (frontier (scalarPoint '' S)) ∧ ContentZero (frontier (scalarPoint '' T)) ∧
  Jordan (scalarPoint '' S) ∧ Jordan (scalarPoint '' T) ∧
  ¬ finiteIntervals S ∧ ¬ finiteIntervals T
end NotesR057.D04.U177.JordanExample
