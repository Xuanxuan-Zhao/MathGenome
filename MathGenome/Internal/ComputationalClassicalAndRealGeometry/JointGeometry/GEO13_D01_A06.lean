import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D01_A06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Partitions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableBasis
noncomputable section

open CategoryTheory
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.EM.Specs (Family ShiftModel spectrum operationAction operationUnit)
open JointGeometry.StableBasis.Specs

namespace JointGeometry.GEO13

private theorem action_cast_degree {S : ShiftModel.{0}} {D : Family.{0}}
    {p q r : ℤ} (h : p + q = r) (a : HClass S D p) (b : HClass S D q) :
    cast (congrArg (HClass S D) h) (operationAction S D a b) =
      (letI := S.shift; ShiftedHom.comp b a h) := by
  subst r
  rfl

private theorem operation_assoc {S : ShiftModel.{0}} {D : Family.{0}}
    {p q r : ℤ} (a : HClass S D p) (b : HClass S D q) (x : HClass S D r) :
    cast (congrArg (HClass S D) (add_assoc p q r))
      (operationAction S D (operationAction S D a b) x) =
        operationAction S D a (operationAction S D b x) := by
  rw [action_cast_degree]
  exact letI := S.shift
    (ShiftedHom.comp_assoc x b a rfl rfl (add_assoc p q r)).symm

private theorem operation_unit {S : ShiftModel.{0}} {D : Family.{0}}
    {q : ℤ} (a : HClass S D q) :
    cast (congrArg (HClass S D) (zero_add q))
      (operationAction S D (operationUnit S D) a) = a ∧
    cast (congrArg (HClass S D) (add_zero q))
      (operationAction S D a (operationUnit S D)) = a := by
  rw [action_cast_degree (zero_add q), action_cast_degree (add_zero q)]
  exact letI := S.shift
    ⟨ShiftedHom.comp_mk₀_id a 0 rfl, ShiftedHom.mk₀_id_comp 0 rfl a⟩

private def emptyIndex : Index 0 :=
  ⟨⟨[], by simp [Specs.JointGeometry.GEO13.isAdmissible,
    Specs.JointGeometry.GEO13.paddedEntry]⟩, rfl⟩

private theorem index_zero_eq_empty (I : Index 0) : I = emptyIndex := by
  apply Subtype.ext
  apply Subtype.ext
  change I.val.val = []
  cases h : I.val.val with
  | nil => rfl
  | cons i tail =>
    have hi := I.val.property.1 i (by simp [h])
    have hsum : i + tail.sum = 0 := by
      simpa [Specs.JointGeometry.GEO13.weight, h] using I.property
    omega

/-- Conditional on the frozen basis and stable-value statements, calculate the
degree series of the actual stable operations via the difference bijection. -/
theorem stableOperationDegreeSeries_conditional
    (hBasis : JointGeometry.StableBasis.Specs.Expected.operationBasis)
    (hStable : JointGeometry.StableBasis.Specs.Expected.stableValue) :
    Specs.Expected.stableOperationDegreeSeries := by
  intro D T A R U hT hAW hL
  obtain ⟨S, c, G, V, sq, hc, hbilinear, hiterate, hbasis⟩ := hBasis D T A R U hT hAW hL
  obtain ⟨_, _, _, _, hnegative⟩ := hStable S D
  let b (q : ℕ) := Classical.choose (hbasis q)
  refine ⟨S, c, G, V, sq, b, hc, hbilinear, ?_, ?_, hiterate, hnegative, ?_, ?_, ?_, ?_⟩
  · intro p q r a m x
    exact operation_assoc a m x
  · intro q a
    exact operation_unit a
  · intro q I
    exact Classical.choose_spec (hbasis q) I
  · refine ⟨emptyIndex, rfl, index_zero_eq_empty, ?_⟩
    exact Classical.choose_spec (hbasis 0) emptyIndex
  · intro q
    let finiteIndex : Finite (Index q) := Finite.of_equiv
      (RestrictedPartition steenrodParts q) (admissibleWeightEquivPartitions q).symm
    exact letI := finiteIndex; (b q).finiteDimensional_of_finite
  · apply PowerSeries.ext
    intro q
    rw [PowerSeries.coeff_mk]
    exact letI := G (spectrum D) q
          letI := V (spectrum D) q
          show (Module.finrank F₂ (HClass S D q) : ℤ) =
              PowerSeries.coeff q (hilbertProduct steenrodParts) from by
            rw [Module.finrank_eq_nat_card_basis (b q), coeff_hilbertProduct_eq_partition_card]
            exact congrArg (fun n : ℕ => (n : ℤ)) (admissible_weight_card q)

end JointGeometry.GEO13

theorem _root_.«JointGeometry».«GEO13».«stableOperationDegreeSeries» : _root_.«JointGeometry».«GEO13».«Specs».«Expected».«stableOperationDegreeSeries» :=
  @_root_.«JointGeometry».«GEO13».«stableOperationDegreeSeries_conditional» (@_root_.«JointGeometry».«StableBasis».«operationBasis») (@_root_.«JointGeometry».«StableBasis».«stableValue»)
