import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DAffineModel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayLimitTests
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingWeight
import Batteries.Tactic.OpenPrivate

open MeasureTheory

namespace ArithmeticShiftLaws.DAffineModel

open ComplexShiftLimits.Companion
open OrdinaryV89 (ProfiniteInt)
open OrdinaryV89.AffineRecords (time)

open private coded_model from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayModel
open private time_scaleTime from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineActions

theorem shiftCoordinates : DAffineModelSpec.shiftCoordinatesStatement := by
  intro k i y
  exact (ArrayActions.shiftCoordinates k).2.2 i y |>.2

theorem dilationCoordinates : DAffineModelSpec.dilationCoordinatesStatement := by
  intro k hk α c y
  exact (ArrayActions.dilationCoordinates hk α).2.2.2 c y.val y.property |>.2

theorem reverseCoordinates : DAffineModelSpec.reverseCoordinatesStatement := by
  intro k hk α c y hz
  refine ⟨?_, OrdinaryV89.CodingWeight.mul_quotient c _ hz, ?_, fun _ _ _ => rfl⟩
  · change time _ = time y.val / (c : ℝ)
    have ht := time_scaleTime ((c : ℝ)⁻¹) (inv_pos.mpr (Nat.cast_pos.mpr c.property))
      y.val.1 y.property.2
    exact ht.trans (by
      change (c : ℝ)⁻¹ * time y.val = time y.val / (c : ℝ)
      rw [mul_comm, ← div_eq_mul_inv])
  · intro j
    congr 1

theorem model : DAffineModelSpec.modelStatement := by
  intro k hk α v N H M limits
  obtain ⟨P, hM, hcoord, hshift, hdilate, hreverse, hnonsingular, hread⟩ :=
    ArrayDivision.prefixModel hk α v N H M limits
  obtain ⟨e⟩ := DiskEncoding.diskCircleEquiv
  obtain ⟨A, hA⟩ := coded_model e P hcoord (fun y => (hshift y).1)
    hdilate hreverse (hread.mono fun _ hy => hy.1)
  refine ⟨P, e, A, hM, hcoord, hshift, hdilate, hreverse, hnonsingular, hread,
    fun c => (OrdinaryV89.CodingRaw.dilationLaw P.toPrefixData c).mpr (P.dilation_law c),
    hA, ?_⟩
  intro t
  rw [← Measure.map_map measurable_subtype_coe (hA.decode_prefix t).measurable,
    (hA.decode_prefix t).map_eq, hM t]

theorem correlation : DAffineModelSpec.correlationStatement :=
  ArrayLimitTests.correlation

theorem window : DAffineModelSpec.windowStatement :=
  ArrayLimitTests.window

end ArithmeticShiftLaws.DAffineModel
