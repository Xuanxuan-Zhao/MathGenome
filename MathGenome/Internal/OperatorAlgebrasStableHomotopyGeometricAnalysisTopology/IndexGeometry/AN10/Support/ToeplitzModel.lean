import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.ToeplitzModel
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Toeplitz.MatrixIndex

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Fredholm
noncomputable section
namespace IndexGeometry.AN10.ToeplitzModel
open ExpandedFA.Toeplitz ExpandedFA.Toeplitz.Definitions.Spec ExpandedFA.Fredholm
open MeasureTheory
set_option maxHeartbeats 800000

theorem model_conditional : Spec.model := by
  refine ⟨Definitions.hardy_identification, Definitions.native_projections, fun _ _ => rfl, ?_⟩
  intro d
  obtain ⟨U, hU⟩ := Definitions.matrix_boundary_unitary d
  refine ⟨U, hU, ?_⟩
  intro f
  constructor
  · intro g i
    refine (Definitions.matrix_multiplication_values d (symbol f) g i).trans ?_
    filter_upwards [(Filter.eventually_all_finset Finset.univ).mpr
      (fun j _ => Definitions.continuous_symbol_values (entry f i j))] with t ht
    exact Finset.sum_congr rfl (fun j hj => congrArg (· * g j t) (ht j hj))
  · intro x i
    have hx : matrixBoundary d (U.symm x) = WithLp.toLp 2 (fun j => (x j).val) := by
      apply PiLp.ext
      intro j
      exact (hU (U.symm x) j).symm.trans (by rw [U.apply_symm_apply])
    change (U (matrixToeplitz (symbol f) (U.symm x)) i).val = _
    rw [hU, ← hx]
    exact congrArg (fun y : VectorBoundaryL2 d => y i)
      (Definitions.matrix_compression d (symbol f) (U.symm x)).1

private theorem coefficients (d : ℕ) (f : Symbol d) :
    ∃ h : IsFredholm (matrixToeplitz (symbol f)),
      fredholmIndex (matrixToeplitz (symbol f)) h = -MatrixLoops.winding (detLoop f) := by
  cases d with
  | succ n => exact MatrixIndex.matrix_index n f
  | zero =>
    have hd : detLoop f = MatrixLoops.powerLoop 0 := by
      apply ContinuousMap.ext
      intro z
      apply Units.ext
      change (f z).val.det = (Circle.toUnits (z ^ (0 : ℤ))).val
      rw [Matrix.det_isEmpty, zpow_zero, map_one]
      rfl
    have : Subsingleton (VectorH2 0) := ⟨fun x y => PiLp.ext fun i => Fin.elim0 i⟩
    refine ⟨⟨?_, inferInstance, inferInstance⟩, ?_⟩
    · exact Set.Finite.isClosed (Set.toFinite _)
    · rw [hd, MatrixLoops.winding_power]
      simp [fredholmIndex, Module.finrank_zero_of_subsingleton]

theorem index_conditional (transport : Fredholm.Spec.transportIndex.{0,0,0,0}) :
    Spec.index := by
  intro d f
  obtain ⟨h, hi⟩ := coefficients d f
  refine ⟨⟨h, hi⟩, ?_⟩
  intro U
  have : CompleteSpace BoundaryH2 := Definitions.hardy_identification.2.completeSpace_coe
  obtain ⟨h', he⟩ := transport _ h U.toContinuousLinearEquiv.symm U.toContinuousLinearEquiv
  exact ⟨h', he.trans hi⟩

end IndexGeometry.AN10.ToeplitzModel

theorem _root_.«IndexGeometry».«AN10».«ToeplitzModel».«index» : _root_.«IndexGeometry».«AN10».«ToeplitzModel».«Spec».«index» :=
  @_root_.«IndexGeometry».«AN10».«ToeplitzModel».«index_conditional» (@_root_.«IndexGeometry».«AN10».«Fredholm».«transportIndex».{0, 0, 0, 0})
theorem _root_.«IndexGeometry».«AN10».«ToeplitzModel».«model» : _root_.«IndexGeometry».«AN10».«ToeplitzModel».«Spec».«model» :=
  @_root_.«IndexGeometry».«AN10».«ToeplitzModel».«model_conditional»
