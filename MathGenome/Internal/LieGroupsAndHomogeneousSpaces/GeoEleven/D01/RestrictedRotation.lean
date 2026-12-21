import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.RestrictedRoots
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedRotation
import Mathlib.Tactic.Ring

/-! The adjoint action used to construct restricted root reflections. -/

namespace GeoEleven.D01.RestrictedRotation

open CartanData CartanAlgebra RestrictedRootDefs RestrictedRoots
open Specs.GeoEleven.D01.RestrictedRotation

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

noncomputable abbrev killingDual : KillingDualType.{u} := killingDualValue

theorem killingDual_pairing : KillingDualPairing.{u} := by
  intro L _ _ _ d a ha χ H
  unfold killingDualValue
  change (CartanData.killingForm L |>.restrict a) _ H = χ H
  exact LinearMap.BilinForm.apply_toDual_symm_apply χ H

private theorem theta_mem_weightSpace (d : Data L) {a : Submodule ℝ L}
    (ha : isMaximalAbelian L d a) {χ : a →ₗ[ℝ] ℝ} {E : L}
    (hE : E ∈ rootSpace L a χ) : d.theta E ∈ rootSpace L a (-χ) := by
  have hmap := theta_rootSpace L d a ha χ
  change (rootSpace L a χ).map _ = rootSpace L a (-χ) at hmap
  rw [← hmap]
  exact ⟨E, hE, rfl⟩

theorem root_bracket : RootBracket.{u} := by
  intro L _ _ _ d a ha χ _ E hE _
  have hθE := theta_mem_weightSpace d ha hE
  have hzero := bracket_rootSpace L d a ha χ (-χ) E (d.theta E) hE hθE
  rw [add_neg_cancel] at hzero
  have hp : ⁅E, d.theta E⁆ ∈ p L d := by
    apply (mem_p_iff d).mpr
    rw [d.theta.map_lie, d.involutive]
    exact (lie_skew (d.theta E) E).symm
  have hmem : ⁅E, d.theta E⁆ ∈ a :=
    (zero_rootSpace L d a ha).1 ▸ ⟨hzero, hp⟩
  let Hχ := killingDual L d a ha.1 χ
  let b := -cartanForm L d.theta E E
  have hb (H : a) :
      CartanData.killingForm L ⁅E, d.theta E⁆ (H : L) = b * χ H := by
    have hH : ⁅d.theta E, (H : L)⁆ = χ H • d.theta E := by
      rw [← lie_skew, mem_rootSpace.mp hθE H, LinearMap.neg_apply, neg_smul, neg_neg]
    change LieModule.traceForm ℝ L L ⁅E, d.theta E⁆ (H : L) = b * χ H
    rw [LieModule.traceForm_apply_lie_apply, hH, map_smul, smul_eq_mul, mul_comm]
    change CartanData.killingForm L E (d.theta E) * χ H = (-(-CartanData.killingForm L E (d.theta E))) * χ H
    rw [neg_neg]
  let D := ⁅E, d.theta E⁆ - b • (Hχ : L)
  have hD : D ∈ a := a.sub_mem hmem (a.smul_mem b Hχ.property)
  have hDD : CartanData.killingForm L D D = 0 := by
    have hpair : CartanData.killingForm L (Hχ : L) D = χ ⟨D, hD⟩ :=
      killingDual_pairing L d a ha.1 χ ⟨D, hD⟩
    change CartanData.killingForm L (⁅E, d.theta E⁆ - b • (Hχ : L)) D = 0
    rw [map_sub (CartanData.killingForm L), LinearMap.sub_apply, map_smul (CartanData.killingForm L),
      LinearMap.smul_apply, smul_eq_mul,
      hb ⟨D, hD⟩, hpair, sub_self]
  have hD0 : D = 0 := by
    by_contra hn
    exact (ne_of_gt (killing_positive_on_p d (ha.1 hD) hn)) hDD
  exact sub_eq_zero.mp hD0

theorem rotation : Rotation.{u} := by
  intro L _ _ _ d a ha χ hχ E hE hE0
  let Hχ := killingDual L d a ha.1 χ
  let U := E + d.theta E
  let V := E - d.theta E
  let plane := Submodule.span ℝ ({(Hχ : L), V} : Set L)
  let b := cartanForm L d.theta E E
  let c := 2 * b * χ Hχ
  have hθE := theta_mem_weightSpace d ha hE
  have hU : U ∈ k L d := by
    apply (mem_k_iff d).mpr
    dsimp [U]
    rw [map_add, d.involutive, add_comm]
  have hV : V ∈ p L d := by
    apply (mem_p_iff d).mpr
    dsimp [V]
    rw [map_sub, d.involutive, neg_sub]
  have hUH (H : a) : ⁅U, (H : L)⁆ = (-χ H) • V := by
    change ⁅E + d.theta E, (H : L)⁆ = (-χ H) • (E - d.theta E)
    rw [← lie_skew, lie_add, mem_rootSpace.mp hE H, mem_rootSpace.mp hθE H,
      LinearMap.neg_apply, neg_smul, ← sub_eq_add_neg, ← smul_sub, neg_smul]
  have hUV : ⁅U, V⁆ = (2 * b) • (Hχ : L) := by
    have hskew : ⁅d.theta E, E⁆ = -⁅E, d.theta E⁆ := (lie_skew (d.theta E) E).symm
    have hbr : ⁅E, d.theta E⁆ = (-b) • (Hχ : L) :=
      root_bracket L d a ha χ hχ E hE hE0
    change ⁅E + d.theta E, E - d.theta E⁆ = (2 * b) • (Hχ : L)
    rw [lie_sub, add_lie, add_lie, lie_self, lie_self, zero_add, add_zero, hskew,
      hbr, ← neg_smul, neg_neg, ← sub_smul, sub_neg_eq_add, ← two_mul]
  have hHχ : Hχ ≠ 0 := by
    intro h0
    apply hχ.1
    ext H
    have hpair := killingDual_pairing L d a ha.1 χ H
    change CartanData.killingForm L (Hχ : L) (H : L) = χ H at hpair
    simpa only [h0, Submodule.coe_zero, map_zero, LinearMap.zero_apply] using hpair.symm
  have hχHχ : 0 < χ Hχ := by
    rw [← killingDual_pairing L d a ha.1 χ Hχ]
    exact killing_positive_on_p d (ha.1 Hχ.property)
      (fun h => hHχ (Subtype.ext h))
  have hc : 0 < c := mul_pos (mul_pos two_pos (d.positive E hE0)) hχHχ
  change U ∈ k L d ∧ V ∈ p L d ∧
    (∀ H : a, ⁅U, (H : L)⁆ = (-χ H) • V) ∧
    ⁅U, V⁆ = (2 * b) • (Hχ : L) ∧
    (∀ H : LinearMap.ker χ, ⁅U, ((H : a) : L)⁆ = 0) ∧ 0 < c ∧
    (∀ Z ∈ plane, ⁅U, Z⁆ ∈ plane) ∧
    (∀ Z ∈ plane, ⁅U, ⁅U, Z⁆⁆ = (-c) • Z)
  refine ⟨hU, hV, hUH, hUV, ?_, hc, ?_, ?_⟩
  · intro H
    rw [hUH, LinearMap.mem_ker.mp H.property, neg_zero, zero_smul]
  · intro Z hZ
    obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hZ
    rw [lie_add, lie_smul, lie_smul, hUH Hχ, hUV]
    exact plane.add_mem
      (plane.smul_mem r (plane.smul_mem _ (Submodule.subset_span (by simp))))
      (plane.smul_mem s (plane.smul_mem _ (Submodule.subset_span (by simp))))
  · have hHH : ⁅U, ⁅U, (Hχ : L)⁆⁆ = (-c) • (Hχ : L) := by
      rw [hUH Hχ, lie_smul, hUV, smul_smul]
      congr 1
      dsimp [c]
      ring
    have hVV : ⁅U, ⁅U, V⁆⁆ = (-c) • V := by
      rw [hUV, lie_smul, hUH Hχ, smul_smul]
      congr 1
      dsimp [c]
      ring
    intro Z hZ
    obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hZ
    simp only [lie_add, lie_smul, hHH, hVV, smul_add]
    rw [smul_comm r (-c), smul_comm s (-c)]

end GeoEleven.D01.RestrictedRotation
