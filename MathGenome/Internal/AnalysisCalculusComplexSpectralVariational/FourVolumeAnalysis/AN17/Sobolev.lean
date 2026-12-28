import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Sobolev
import MathGenome.Internal.VariationalMethods.VariationalNotes.Sobolev.Spaces
import Mathlib.Topology.Algebra.Module.Equiv.Pi

noncomputable section
open TopologicalSpace VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.Sobolev

section
variable {d : ℕ} (Ω : Opens (Domain d)) (m : ℕ) (p : Exponent)

abbrev W1p := VariationalNotes.Sobolev.W1p Ω m p
abbrev W1pZero := VariationalNotes.Sobolev.W1pZero Ω m p
abbrev H1 := VariationalNotes.Sobolev.H1 Ω m
abbrev H1Zero := VariationalNotes.Sobolev.H1Zero Ω m
abbrev value := VariationalNotes.Sobolev.value Ω m p
abbrev gradient := VariationalNotes.Sobolev.gradient Ω m p
abbrev zeroSubmodule := VariationalNotes.Sobolev.zeroSubmodule Ω m p
abbrev affineClass := VariationalNotes.Sobolev.affineClass Ω m p

end

theorem norm_eq : Spec.NormFormula := VariationalNotes.Sobolev.source_norm
theorem zero_closure : Spec.ZeroClosure := VariationalNotes.Sobolev.zero_closure
theorem smooth_inclusion : Spec.SmoothInclusion := VariationalNotes.Sobolev.smooth_vector_inclusion
theorem value_injective : Spec.ValueInjective := VariationalNotes.Sobolev.class_injective
theorem value_range : Spec.ValueRange := VariationalNotes.Sobolev.class_range

theorem graph_closed : Spec.GraphClosed := by
  intro d m Ω p
  exact weakDerivativeGraph_closed Ω p

/-- Evaluate the coordinate equivalence at the sole target coordinate. -/
def scalarEquiv {d : ℕ} (Ω : Opens (Domain d)) (p : Exponent) :
    W1p Ω 1 p ≃L[ℝ] P102.U4.Sobolev ℝ Ω 1 p.ennreal :=
  (coordinateEquiv Ω p).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ _)

theorem scalar_identification : Spec.ScalarIdentification := by
  intro d Ω p
  refine ⟨scalarEquiv Ω p, fun u => toCoordinates_value Ω p u 0,
    fun u j => toCoordinates_derivative Ω p u 0 j, ?_⟩
  intro u
  rw [zero_mem_iff_coordinates]
  constructor
  · exact fun h => h 0
  · intro h i
    rw [Subsingleton.elim i 0]
    exact h

end FourVolumeAnalysis.AN17.Sobolev
