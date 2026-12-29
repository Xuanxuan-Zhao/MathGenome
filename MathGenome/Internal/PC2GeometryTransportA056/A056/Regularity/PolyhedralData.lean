import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.PolyhedralData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.HausdorffData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.EuclideanData

noncomputable section
open MeasureTheory TopologicalSpace
open scoped ENNReal
namespace A056

namespace PolyhedralData
abbrev AmbientCurrent (N : ℕ) (m : ℤ) := Current (⊤ : Opens (E N)) m
abbrev IsChainBox := @A056.IsChainBox
abbrev FullPolytope := @A056.FullPolytope
abbrev constantCurrent := @A056.constantCurrent
abbrev pointCurrent := @A056.pointCurrent
abbrev polytopeCurrent := @A056.polytopeCurrent
abbrev polyhedralGenerators := @A056.polyhedralGenerators
abbrev polyhedralIn := @A056.polyhedralIn
abbrev PolyhedralChain := @A056.PolyhedralChain
abbrev polyhedralMass := @A056.polyhedralMass
abbrev fillingBoundary := @A056.fillingBoundary
abbrev polyhedralFlat := @A056.polyhedralFlat
abbrev parameterSimplex := @A056.parameterSimplex
abbrev simplexEdges := @A056.simplexEdges
abbrev simplexParam := @A056.simplexParam
abbrev orderedSimplex := @A056.orderedSimplex
end PolyhedralData

theorem polyhedral_outside : PolyhedralDataSpec.polyhedral_outside := by
  intro N m h
  let _ : Subsingleton (Current (⊤ : Opens (E N)) m) := current_outside h
  exact ⟨fun A B => Subtype.ext (Subsingleton.elim A.val B.val)⟩

private abbrev normInst (F : Type) [NormedAddCommGroup F] : ContinuousENorm F := inferInstance
local instance polyhedralExteriorENorm {N : ℕ} {m : ℤ} : ContinuousENorm (ExteriorVector N m) :=
  normInst (ExteriorVector N m)

set_option maxHeartbeats 1000000 in
theorem constantCurrent_apply {N : ℕ} {m : ℤ} (μ : Measure (E N)) [IsFiniteMeasure μ]
    (ξ : ExteriorVector N m) (α : TestForm (⊤ : Opens (E N)) m) :
    constantCurrent μ ξ α = ∫ x, ξ (α x) ∂μ := by
  have h : LocallyIntegrableOn (fun _ => ξ) (⊤ : Opens (E N)) μ :=
    locallyIntegrableOn_const ξ
  unfold constantCurrent
  rw [TestFunction.integralAgainstBilinCLM_apply, ite_eq_left h]
  rfl

theorem pointCurrent_apply : PolyhedralDataSpec.pointCurrent_apply := by
  intro N x α
  rw [pointCurrent, constantCurrent_apply, integral_dirac]
  rfl

theorem fullPolytope_measure_lt_top {N k : ℕ} (f : E k →ᵃⁱ[ℝ] E N)
    {P : Set (E k)} (h : FullPolytope P) : H (k : ℝ) (f '' P) < ∞ := by
  obtain ⟨⟨s, hs, rfl⟩, _⟩ := h
  rw [H, Measure.smul_apply, smul_eq_mul, c_natCast,
    f.isometry.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg k))]
  apply ENNReal.mul_lt_top
  · exact ENNReal.div_lt_top (show ω k ≠ ∞ from measure_ball_lt_top.ne) (by positivity)
  · have hfin := hs.isCompact_convexHull (𝕜 := ℝ) |>.measure_lt_top
      (μ := Measure.hausdorffMeasure (Module.finrank ℝ (E k) : ℝ))
    simpa [E] using hfin

theorem polytopeCurrent_apply : PolyhedralDataSpec.polytopeCurrent_apply := by
  intro N k f P h α
  let _ : IsFiniteMeasure ((H (k : ℝ)).restrict (f '' P)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact fullPolytope_measure_lt_top f h⟩
  rw [polytopeCurrent, constantCurrent_apply]
  rfl

theorem orderedSimplex_degenerate : PolyhedralDataSpec.orderedSimplex_degenerate := by
  intro N k v h
  rw [orderedSimplex, ite_eq_right h]

theorem orderedSimplex_apply : PolyhedralDataSpec.orderedSimplex_apply := by
  intro N k v h α
  have hc : IsCompact (parameterSimplex k) :=
    ((Set.finite_range (EuclideanSpace.basisFun (Fin k) ℝ)).insert 0).isCompact_convexHull ℝ
  let _ : IsFiniteMeasure ((euclideanVolume k).restrict (parameterSimplex k)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hc.measure_lt_top⟩
  have hf : Continuous (simplexParam v) := by
    unfold simplexParam
    fun_prop
  rw [orderedSimplex, ite_eq_left h, constantCurrent_apply, integral_map hf.aemeasurable]
  · rfl
  · exact ((frameVector (simplexEdges v)).continuous.comp α.continuous).aestronglyMeasurable

end A056
