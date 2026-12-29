import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U061.Rayleigh

/-! R057-P2-01-061. Inner maximum on each positive-dimensional complex subspace. -/
open MeasureTheory P201 P201Specs.Dirichlet
open scoped ENNReal Matrix.Norms.Elementwise
namespace Specs.NotesR057.P201.U061
open Specs.NotesR057.P201.U059

def exists_maximumC : Prop := ∀ {m : ℕ} (Ω : Domain (m+1)) (A : MatrixField (m+1)),
  MemLp A ∞ (domainMeasure Ω) → ∀ (k : ℕ) (W : Submodule ℂ (Vℂ Ω)),
  Module.finrank ℂ W = k + 1 → ∃ r : ℝ, MaximumC Ω A W r

end Specs.NotesR057.P201.U061
