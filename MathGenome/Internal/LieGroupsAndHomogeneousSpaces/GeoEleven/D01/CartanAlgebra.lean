import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.CartanData
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanAlgebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! Algebraic identities for a real Cartan involution. -/

namespace GeoEleven.D01.CartanAlgebra

open CartanData
open Specs.GeoEleven.D01.CartanAlgebra

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L]

theorem mem_k_iff (d : Data L) {x : L} : x ∈ k L d ↔ d.theta x = x := by
  change x ∈ Module.End.eigenspace d.theta.toLinearEquiv.toLinearMap 1 ↔ _
  rw [Module.End.mem_eigenspace_iff, one_smul]
  rfl

theorem mem_p_iff (d : Data L) {x : L} : x ∈ p L d ↔ d.theta x = -x := by
  change x ∈ Module.End.eigenspace d.theta.toLinearEquiv.toLinearMap (-1) ↔ _
  rw [Module.End.mem_eigenspace_iff, neg_one_smul]
  rfl

theorem eigenspaces_complementary : EigenspacesComplementary.{u} := by
  intro L _ _ _ d
  refine ⟨Submodule.disjoint_def.mpr ?_, Submodule.codisjoint_iff_exists_add_eq.mpr ?_⟩
  · intro x hx hy
    have h : x = -x := ((mem_k_iff d).mp hx).symm.trans ((mem_p_iff d).mp hy)
    have h₂ : (2 : ℝ) • x = 0 := by
      calc
        (2 : ℝ) • x = x + x := two_smul ℝ x
        _ = x + -x := congrArg (x + ·) h
        _ = 0 := add_neg_cancel x
    exact (smul_eq_zero.mp h₂).resolve_left (by norm_num)
  · intro x
    refine ⟨(1 / 2 : ℝ) • (x + d.theta x), (1 / 2 : ℝ) • (x - d.theta x), ?_, ?_, ?_⟩
    · apply (mem_k_iff d).mpr
      rw [map_smul, map_add, d.involutive x, add_comm (d.theta x) x]
    · apply (mem_p_iff d).mpr
      rw [map_smul, map_sub, d.involutive x, ← smul_neg, neg_sub]
    · rw [← smul_add]
      have h : (x + d.theta x) + (x - d.theta x) = (2 : ℝ) • x := by
        rw [two_smul]
        abel
      rw [h, smul_smul]
      norm_num

theorem automorphism_preserves_killing : AutomorphismPreservesKilling.{u} := by
  intro L _ _ _ A x y
  exact LieAlgebra.killingForm_of_equiv_apply A x y

theorem killing_orthogonal : KillingOrthogonal.{u} := by
  intro L _ _ _ d x y hx hy
  have h := automorphism_preserves_killing d.theta x y
  change killingForm L (d.theta x) (d.theta y) = killingForm L x y at h
  rw [(mem_k_iff d).mp hx, (mem_p_iff d).mp hy, map_neg] at h
  exact CharZero.neg_eq_self_iff.mp h

private theorem cartan_form_apply (d : Data L) (x y : L) :
    cartanForm L d.theta x y = -killingForm L x (d.theta y) := rfl

theorem killing_negative_on_k : KillingNegativeOnK.{u} := by
  intro L _ _ _ d x hx hne
  have h : 0 < cartanForm L d.theta x x := d.positive x hne
  rwa [cartan_form_apply, (mem_k_iff d).mp hx, neg_pos] at h

theorem killing_positive_on_p : KillingPositiveOnP.{u} := by
  intro L _ _ _ d x hx hne
  have h : 0 < cartanForm L d.theta x x := d.positive x hne
  rwa [cartan_form_apply, (mem_p_iff d).mp hx, map_neg, neg_neg] at h

theorem bracket_kk : BracketKK.{u} := by
  intro L _ _ _ d x y hx hy
  apply (mem_k_iff d).mpr
  rw [d.theta.map_lie, (mem_k_iff d).mp hx, (mem_k_iff d).mp hy]

theorem bracket_kp : BracketKP.{u} := by
  intro L _ _ _ d x y hx hy
  apply (mem_p_iff d).mpr
  rw [d.theta.map_lie, (mem_k_iff d).mp hx, (mem_p_iff d).mp hy, lie_neg]

theorem bracket_pk : BracketPK.{u} := by
  intro L _ _ _ d x y hx hy
  apply (mem_p_iff d).mpr
  rw [d.theta.map_lie, (mem_p_iff d).mp hx, (mem_k_iff d).mp hy, neg_lie]

theorem bracket_pp : BracketPP.{u} := by
  intro L _ _ _ d x y hx hy
  apply (mem_k_iff d).mpr
  rw [d.theta.map_lie, (mem_p_iff d).mp hx, (mem_p_iff d).mp hy, neg_lie, lie_neg, neg_neg]

theorem automorphism_adjoint : AutomorphismAdjoint.{u} := by
  intro L _ _ _ d A
  symm
  apply (CartanData.adjoint_iff L d _ _).mpr
  intro x y
  change -killingForm L (A x) (d.theta y) =
    -killingForm L x (d.theta (d.theta (A.symm (d.theta y))))
  rw [d.involutive (A.symm (d.theta y))]
  have h := automorphism_preserves_killing A x (A.symm (d.theta y))
  rw [LieEquiv.apply_symm_apply] at h
  exact congrArg Neg.neg h

theorem ad_adjoint : AdAdjoint.{u} := by
  intro L _ _ _ d x
  symm
  apply (CartanData.adjoint_iff L d _ _).mpr
  intro y z
  change -LieModule.traceForm ℝ L L ⁅x, y⁆ (d.theta z) =
    -LieModule.traceForm ℝ L L y (d.theta (-⁅d.theta x, z⁆))
  rw [map_neg, d.theta.map_lie, d.involutive x, map_neg, LieModule.traceForm_apply_lie_apply']

end GeoEleven.D01.CartanAlgebra
