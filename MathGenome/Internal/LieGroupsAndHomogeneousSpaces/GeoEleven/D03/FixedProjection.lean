import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.FixedProjection
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.HaarProbability
import Mathlib.MeasureTheory.Group.MeasurableEquiv

namespace GeoEleven.D03

open AN06.Groups (UnitaryRepresentation)
open AN06.Groups.Haar (compactHaar)
open MeasureTheory
open scoped InnerProductSpace

universe u v

variable {J : Type u} {E : Type v} [Group J] [TopologicalSpace J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The closed subspace of vectors fixed by every group element. -/
abbrev fixedSubmodule (U : UnitaryRepresentation J E) : ClosedSubmodule ℂ E :=
  Specs.GeoEleven.D03.FixedProjection.fixedSubmodule U

@[simp]
theorem mem_fixedSubmodule (U : UnitaryRepresentation J E) (v : E) :
    v ∈ fixedSubmodule U ↔ ∀ j, U j v = v :=
  Iff.rfl

variable [CompleteSpace E]

/-- Orthogonal projection onto the fixed vectors, as a bounded operator on the space. -/
noncomputable def fixedProjection (U : UnitaryRepresentation J E) : E →L[ℂ] E :=
  (fixedSubmodule U).toSubmodule.starProjection

variable [IsTopologicalGroup J] [T2Space J] [CompactSpace J]
  [MeasurableSpace J] [BorelSpace J]

omit [CompleteSpace E] in
theorem integrable_orbit (U : UnitaryRepresentation J E) (v : E) :
    Integrable (fun j => U j v) (compactHaar J) :=
  (U.continuous_orbit v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [CompleteSpace E] in
theorem norm_haarAverage_le (U : UnitaryRepresentation J E) (v : E) :
    ‖∫ j, U j v ∂compactHaar J‖ ≤ ‖v‖ := by
  calc
    ‖∫ j, U j v ∂compactHaar J‖ ≤ ∫ j, ‖U j v‖ ∂compactHaar J :=
      norm_integral_le_integral_norm _
    _ = ‖v‖ := by
      simp only [LinearIsometryEquiv.norm_map, integral_const, probReal_univ, one_smul]

theorem haarAverage_mem_fixedSubmodule (U : UnitaryRepresentation J E) (v : E) :
    (∫ j, U j v ∂compactHaar J) ∈ fixedSubmodule U := by
  rw [mem_fixedSubmodule]
  intro a
  have hshift : MeasurePreserving (MeasurableEquiv.mulLeft a) (compactHaar J) (compactHaar J) :=
    GeoEleven.C06.HaarProbability.compactHaar_measurePreserving_mul_left J a
  calc
    U a (∫ j, U j v ∂compactHaar J) = ∫ j, U a (U j v) ∂compactHaar J :=
      ((U a).toLinearIsometry.integral_comp_comm _).symm
    _ = ∫ j, U (MeasurableEquiv.mulLeft a j) v ∂compactHaar J := by
      congr with j
      change U a (U j v) = U (a * j) v
      rw [map_mul]
      rfl
    _ = ∫ j, U j v ∂compactHaar J := hshift.integral_comp' (fun j => U j v)

theorem haarAverage_eq_of_mem_fixedSubmodule (U : UnitaryRepresentation J E) (v : E)
    (hv : v ∈ fixedSubmodule U) : (∫ j, U j v ∂compactHaar J) = v := by
  simp only [(mem_fixedSubmodule U v).mp hv, integral_const, probReal_univ, one_smul]

/-- Inversion invariance and unitarity give the adjoint identity for the average. -/
theorem haarAverage_inner (U : UnitaryRepresentation J E) (v w : E) :
    ⟪∫ j, U j v ∂compactHaar J, w⟫_ℂ = ⟪v, ∫ j, U j w ∂compactHaar J⟫_ℂ := by
  have hinv : MeasurePreserving (MeasurableEquiv.inv J) (compactHaar J) (compactHaar J) :=
    GeoEleven.C06.HaarProbability.compactHaar_measurePreserving_inv J
  calc
    ⟪∫ j, U j v ∂compactHaar J, w⟫_ℂ = ∫ j, ⟪U j v, w⟫_ℂ ∂compactHaar J := by
      rw [← inner_conj_symm (𝕜 := ℂ) (∫ j, U j v ∂compactHaar J) w]
      change starRingEnd ℂ ((innerSL ℂ w) (∫ j, U j v ∂compactHaar J)) = _
      rw [← (innerSL ℂ w).integral_comp_comm (integrable_orbit U v), ← integral_conj]
      exact integral_congr_ae (Filter.Eventually.of_forall fun j => inner_conj_symm _ _)
    _ = ∫ j, ⟪v, U (MeasurableEquiv.inv J j) w⟫_ℂ ∂compactHaar J := by
      congr with j
      change ⟪U j v, w⟫_ℂ = ⟪v, U j⁻¹ w⟫_ℂ
      rw [(U j).inner_map_eq_flip]
      change ⟪v, (U.toMonoidHom j).symm w⟫_ℂ = ⟪v, U.toMonoidHom j⁻¹ w⟫_ℂ
      rw [map_inv]
      rfl
    _ = ∫ j, ⟪v, U j w⟫_ℂ ∂compactHaar J := hinv.integral_comp' (fun j => ⟪v, U j w⟫_ℂ)
    _ = ⟪v, ∫ j, U j w ∂compactHaar J⟫_ℂ :=
      (innerSL ℂ v).integral_comp_comm (integrable_orbit U w)

/-- The projection is the vector-valued Bochner average of the orbit. -/
theorem fixedProjection_apply (U : UnitaryRepresentation J E) (v : E) :
    fixedProjection U v = ∫ j, U j v ∂compactHaar J := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := (fixedSubmodule U).toSubmodule) (haarAverage_mem_fixedSubmodule U v)
  intro w hw
  rw [inner_sub_left, haarAverage_inner, haarAverage_eq_of_mem_fixedSubmodule U w hw, sub_self]

end GeoEleven.D03
