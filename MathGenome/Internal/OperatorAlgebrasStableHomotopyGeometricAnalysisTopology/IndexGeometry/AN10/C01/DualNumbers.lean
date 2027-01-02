import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C01.DualNumbers
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Banach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace IndexGeometry.AN10.C01.DualNumbers
open Specs.IndexGeometry.AN10.C01.DualNumbers
open TrivSqZeroExt
open scoped DualNumber

local notation "D" => DualNumber ℂ

theorem dualNumbers : Specs.IndexGeometry.AN10.C01.DualNumbers.dualNumbers := by
  have vanish (χ : Banach.Character D) : χ.val ε = 0 := by
    have h : χ.val ε * χ.val ε = 0 := by
      rw [← χ.property.2, DualNumber.eps_mul_eps, map_zero]
    exact mul_self_eq_zero.mp h
  have hs : Specs.IndexGeometry.AN10.Banach.spectrum D ε = {0} := by
    ext z
    change (¬ IsUnit (algebraMap ℂ D z - ε)) ↔ z = 0
    rw [isUnit_iff_isUnit_fst, isUnit_iff_ne_zero, not_not]
    change z - 0 = 0 ↔ _
    rw [sub_zero]
  refine ⟨⟨inferInstance, inferInstance, inferInstance⟩, ?_, ?_, ?_, ?_, ?_,
    funext vanish, ?_, ?_, hs, ?_, ?_⟩
  · let e : D ≃ₗ[ℂ] (ℂ × ℂ) :=
      { toFun := fun x => (x.fst, x.snd)
        invFun := fun p => (p.1, p.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]
  · intro a b
    change element a b = inl a + b • (ε : D)
    rw [← DualNumber.inr_eq_smul_eps]
    apply TrivSqZeroExt.ext <;> simp [element]
  · intro a b
    exact TrivSqZeroExt.norm_def (element a b)
  · let p : D →ₐ[ℂ] ℂ := fstHom ℂ ℂ ℂ
    let e := Banach.characterEquiv (A := D)
    refine ⟨e.symm p, fun _ => rfl, fun ψ => ?_⟩
    apply e.injective
    rw [e.apply_symm_apply]
    apply DualNumber.algHom_ext
    exact vanish ψ
  · intro h
    have he := congrArg TrivSqZeroExt.snd h
    exact one_ne_zero (α := ℂ) he
  · intro a b
    exact isUnit_iff_isUnit_fst.trans isUnit_iff_ne_zero
  · intro a b ha
    rw [mul_comm (element a⁻¹ _), and_self]
    apply TrivSqZeroExt.ext
    · exact mul_inv_cancel₀ ha
    · rw [DualNumber.snd_mul]
      change a * (-(a⁻¹ ^ 2) * b) + b * a⁻¹ = 0
      field_simp
      <;> ring
  · unfold Specs.IndexGeometry.AN10.Banach.radius
    simp [hs]
  · rw [DualNumber.eps, norm_inr, norm_one]

end IndexGeometry.AN10.C01.DualNumbers
