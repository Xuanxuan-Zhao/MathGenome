import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.D02_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.CauchyClasses
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.ArchDensity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.C05_03

namespace JointFoundations.FND01.D02_02

open CauchyClasses C05_03

theorem fraction_embedding : Specs.fraction_embedding := by
  obtain ⟨e, hord, he, _⟩ := C05_03.rational_model.{0}
  let : Field Q := e.field
  let : LinearOrder Q := LinearOrder.lift' e e.injective
  let E : Q ≃+* ℚ := e.ringEquiv
  refine ⟨e, hord, he, (Rat.castHom ℝ).comp E.toRingHom, ?_, ?_⟩
  · intro x y h
    exact constant_embedding.2.1 (show E x < E y from h)
  · intro q
    exact (constant_embedding.1 (e q)).symm

theorem ordered_field_of_classes : Specs.ordered_field_of_classes :=
  ⟨cauchy_iff, quotient_map, mk_surjective, mk_eq_iff, mk_add, mk_mul, mk_neg,
    mk_pos_iff, archimedean_field, constant_embedding⟩

theorem rational_density {x y : ℝ} (h : x < y) :
    ∃ q : ℚ, x < Rat.castHom ℝ q ∧ Rat.castHom ℝ q < y :=
  ArchDensity.rationalDensity archimedean_field.2 h

theorem representative_converges (a : CauSeq ℚ abs) :
    FieldConverges (fun n => Rat.castHom ℝ (a n)) (Real.mk a) := by
  intro ε hε
  obtain ⟨r, hr, hrε⟩ := rational_density hε
  have hr' : 0 < r := (Rat.cast_pos (K := ℝ)).mp hr
  obtain ⟨N, hN⟩ := (cauchy_iff a).mpr a.property r hr'
  refine ⟨N, fun n hn => ?_⟩
  rw [abs_sub_comm]
  apply lt_of_le_of_lt _ hrε
  refine Real.mk_near_of_forall_near ⟨N, fun m hm => ?_⟩
  change |(a m : ℝ) - (a n : ℝ)| ≤ (r : ℝ)
  rw [← Rat.cast_sub, ← Rat.cast_abs]
  exact Rat.cast_le.mpr (hN m n hm hn).le

end JointFoundations.FND01.D02_02
