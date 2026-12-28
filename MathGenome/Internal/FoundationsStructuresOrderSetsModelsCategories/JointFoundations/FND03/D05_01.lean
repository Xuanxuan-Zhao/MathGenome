import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D05_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.StandardPart

noncomputable section
open JointFoundations.FND03.StandardPart
universe u
namespace JointFoundations.FND03.D05_01
variable {I : Type u} (U : Ultrafilter I)

def standardHom : finiteRing U →+* ℝ where
  toFun x := st U x.val
  map_zero' := st_diag U 0
  map_one' := st_diag U 1
  map_add' x y := by
    apply (tiny_iff_st U (x+y : finiteRing U).property _).mp
    change Tiny U (x.val + y.val - diag U _)
    rw [map_add, add_sub_add_comm]
    exact tiny_add U (tiny_st U x.property) (tiny_st U y.property)
  map_mul' x y := by
    apply (tiny_iff_st U (x*y : finiteRing U).property _).mp
    change Tiny U (x.val * y.val - diag U _)
    rw [map_mul]
    have h := tiny_add U (tiny_mul U x.property (tiny_st U y.property))
      (tiny_mul U (bounded_diag U (st U y.val)) (tiny_st U x.property))
    rw [mul_sub, mul_comm (diag U (st U y.val)), sub_mul, sub_add_sub_cancel] at h
    exact h

theorem standardHom_mono : Monotone (standardHom U) := by
  intro x y hxy
  obtain ⟨r, _, hr⟩ := show Bounded U x.val from x.property
  obtain ⟨s, _, hs⟩ := show Bounded U y.val from y.property
  change st U x.val ≤ st U y.val
  apply csSup_le
  · exact ⟨-r, show diag U (-r) ≤ x.val by rw [map_neg]; exact (abs_le.mp hr).1⟩
  intro t ht
  apply le_csSup (s := {a : ℝ | diag U a ≤ y.val}) _ (show diag U t ≤ y.val from le_trans ht hxy)
  exact ⟨s, fun _ ha => (diag_le U).mp (le_trans ha (abs_le.mp hs).2)⟩

theorem quotientTheorem : Specs.JointFoundations.FND03.D05_01.quotientTheorem.{u} := by
  intro I U
  let f := standardHom U
  have hf : Function.Surjective f := fun r => ⟨⟨diag U r, bounded_diag U r⟩, st_diag U r⟩
  have hm := RingHom.ker_isMaximal_of_surjective f hf
  have mono : Monotone f := standardHom_mono U
  refine ⟨finiteRing U, fun _ => Iff.rfl, bounded_diag U, RingHom.ker f, ?_, ?_, hm,
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp hm, ?_, f, fun _ => rfl, hf, rfl, ?_⟩
  · intro x
    rw [RingHom.mem_ker]
    change st U x.val = 0 ↔ Tiny U x.val
    simpa only [map_zero, sub_zero] using (tiny_iff_st U x.property 0).symm
  · intro x y z hx hz hxy hyz
    rw [RingHom.mem_ker] at hx hz ⊢
    exact le_antisymm ((mono hyz).trans_eq hz) (hx.symm.trans_le (mono hxy))
  · intro x
    exact ⟨st U x.val, tiny_st U x.property, fun r hr => ((tiny_iff_st U x.property r).mp hr).symm⟩
  · let e := RingHom.quotientKerEquivOfSurjective hf
    let _ := LinearOrder.lift' e e.injective
    refine ⟨inferInstance, Function.Injective.isStrictOrderedRing e (map_zero e) (map_one e)
      (map_add e) (map_mul e) Iff.rfl Iff.rfl, ⟨e, Iff.rfl⟩, ?_, ?_⟩
    · exact RingHom.quotientKerEquivOfSurjective_apply_mk hf
    intro x y h
    change e (Ideal.Quotient.mk _ x) < e (Ideal.Quotient.mk _ y) ↔ x < y
    have ne := e.injective.ne h
    simp only [e, RingHom.quotientKerEquivOfSurjective_apply_mk] at ne ⊢
    exact ⟨fun hlt => lt_of_not_ge fun hyx => hlt.not_ge (mono hyx),
      fun hlt => lt_of_le_of_ne (mono hlt.le) ne⟩

end JointFoundations.FND03.D05_01
