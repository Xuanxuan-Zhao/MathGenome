import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.Directed
import MathGenome.Internal.NotesSupplements057.NotesR057.D04.U173.Expansion
import MathGenome.Internal.NotesSupplements057.NotesR057.D04.U173.Refine
import MathGenome.Internal.NotesSupplements057.NotesR057.D04.U173.Cancel

/-! R057-D04-173. Sum the actual integrals before cancelling across piece types. -/
open scoped Classical
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.NotesR057.D04.U173.Chains.Model
open Specs.NotesR057.D04.U173.Directed

namespace NotesR057.D04.U173.Directed

theorem directed : directedType := by
  rintro d n m r O P a outer ⟨k, L, hL, ⟨A⟩⟩ ω hω
  have h₀ : IsCrForm (some 0) O ω :=
    ⟨hω.1, fun i => ((D04.crOn_iff_contDiffOn 1 O _ hω.1).mp (hω.2 i)).continuousOn⟩
  obtain ⟨I, hI, hsum⟩ := Expansion.expansion P a ω hω
  refine ⟨I, hI, hsum.trans ?_⟩
  rw [← Chains.original_chain P a]
  exact (Refine.invariant ω h₀ hL).trans (Cancel.cancel L outer A ω h₀)

theorem signed_points : signed_pointsType := by
  intro n m r O P a outer h ω hω
  obtain ⟨I, hI, hsum⟩ := directed P a outer h ω hω
  refine ⟨I, hI, hsum.trans ?_⟩
  simp only [chain, map_sum, D04.GeometricPatches.chain_integral_single]
  apply Finset.sum_congr rfl
  intro i _
  rw [zsmul_eq_mul, Int.cast_mul, Chains.signInt_cast (outer i).orientation]
  congr 1
  simpa only [LinearEquiv.apply_symm_apply] using
    Refine.points (outer i).weighted (fun y => scalarCovector.symm (ω y))

end NotesR057.D04.U173.Directed
