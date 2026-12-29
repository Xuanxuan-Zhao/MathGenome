import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.Expansion
import MathGenome.Internal.NotesSupplements057.NotesR057.D04.U173.Chains
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.WeightedStokes

/-! R057-D04-173. Both kinds of pieces contribute to one integer patch chain. -/
namespace NotesR057.D04.U173.Expansion

open Specs.NotesR057.D04.U173.Expansion
open Specs.FourVolumeAnalysis.AN02.WeightedStokes
open Specs.D04.C15.FinitePiecewiseStokes.Model (plainPatch)

theorem expansion : expansionType := by
  intro d n m O P a ω hω
  refine ⟨fun j => ∑ t, faceIntegral ((P j).face t) ω,
    fun j => FourVolumeAnalysis.AN02.WeightedStokes.piece_expansion (P j) ω hω, ?_⟩
  unfold Specs.NotesR057.D04.U173.Chains.Model.boundary
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [D04.GeometricPatches.chain_integral_single, zsmul_eq_mul, Int.cast_mul,
    Chains.signInt_cast ((P j).face t).sign, mul_assoc]
  rfl

end NotesR057.D04.U173.Expansion
