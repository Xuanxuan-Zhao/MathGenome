import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.UnitaryAction
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinModule
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCover

noncomputable section

namespace Geo0702.Spin

open SpinModuleSpec UnitaryActionSpec
open scoped ContDiff InnerProductSpace

private theorem unitVectorActsUnitarily {n m : ℕ}
    (spin : CliffordModule n (Spinors m)) (π : Cl n →ₐ[ℝ] End m)
    (hπ : ∀ v, π (ι n v) = spin.c v) (u : V n) (hu : ‖u‖ = 1) :
    Module.End.toContinuousLinearMap (Spinors m) (π (ι n u)) ∈ unitary (Operator m) := by
  have hsq : spin.c u * spin.c u = -1 := by
    rw [← hπ, ← map_mul, ι_square, real_inner_self_eq_norm_mul_norm, hu,
      mul_one, map_neg, map_one, map_neg, map_one]
  let T : Operator m := Module.End.toContinuousLinearMap (Spinors m) (spin.c u)
  have hstar : star T = -T := by
    change (LinearMap.toContinuousLinearMap (spin.c u)).adjoint = _
    rw [← LinearMap.adjoint_toContinuousLinearMap, spin.skewAdjoint, map_neg]
    rfl
  have hsqT : T * T = -1 := by
    dsimp [T]
    rw [← map_mul, hsq, map_neg, map_one]
  rw [hπ]
  change T ∈ unitary (Operator m)
  change T ∘L T = -1 at hsqT
  simp only [Unitary.mem_iff, hstar, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, hsqT, neg_neg, and_self]

theorem unitaryAction : UnitaryAction := by
  intro n m hn hdim
  obtain ⟨spin, hc, π, hπ⟩ := spinModuleConstruction n m hn hdim
  let toOperator := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Spinors m)
  let φ : Cl n →* Operator m := toOperator.toMonoidHom.comp π.toMonoidHom
  let restricted : SpinGroup n →* Operator m :=
    φ.comp ((Units.coeHom (Cl n)).comp (spinSubgroup n).subtype)
  have hword (l : List {u : V n // ‖u‖ = 1}) :
      φ (SpinActionSpec.wordValue l) ∈ unitary (Operator m) := by
    induction l with
    | nil =>
        change φ 1 ∈ unitary (Operator m)
        rw [map_one]
        exact one_mem _
    | cons u l ih =>
        change φ (ι n u.val * SpinActionSpec.wordValue l) ∈ unitary (Operator m)
        rw [map_mul]
        exact mul_mem (unitVectorActsUnitarily spin π hπ u.val u.property) ih
  have hunit (s : SpinGroup n) : restricted s ∈ unitary (Operator m) := by
    obtain ⟨l, _, hl⟩ := (mem_spin_iff_even_word n s.val).mp s.property
    change φ (spinVal s) ∈ unitary (Operator m)
    rw [show spinVal s = SpinActionSpec.wordValue l from hl]
    exact hword l
  let ρ := restricted.codRestrict (unitary (Operator m)) hunit
  have hρ (s : SpinGroup n) : ((ρ s : Operator m) : End m) = π (spinVal s) := rfl
  refine ⟨π, fun v => (hπ v).trans (congrArg (fun c : V n →ₗ[ℝ] End m => c v) hc),
    ρ, hρ, ?_, ?_⟩
  · intro e A B s x hx
    let : FiniteDimensional ℝ (Operator m) := Module.Finite.trans ℂ _
    let b := Module.finBasis ℝ (Operator m)
    let L : Cl n →ₗ[ℝ] Operator m :=
      (toOperator.toLinearEquiv.toLinearMap.restrictScalars ℝ).comp π.toLinearMap
    rw [← b.equivFunL.comp_contDiffAt_iff, contDiffAt_pi]
    intro i
    let l : Cl n →ₗ[ℝ] ℝ := (LinearMap.proj i).comp (b.equivFun.toLinearMap.comp L)
    exact B.inclusion_smooth s x hx l
  · intro s v
    rw [← map_inv ρ s, hρ s, hρ (s⁻¹), ← hc, ← hπ v, ← map_mul, ← map_mul]
    have h := q_conjugation n hn s v
    change ι n ((SpinActionSpec.q n hn s).val v) =
      spinVal s * ι n v * spinVal (s⁻¹) at h
    rw [← h, hπ]

end Geo0702.Spin
