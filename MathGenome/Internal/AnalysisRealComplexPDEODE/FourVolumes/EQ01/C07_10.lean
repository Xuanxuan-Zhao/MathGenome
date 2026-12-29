import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C07_10
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach

namespace FourVolumes.EQ01.C07_10
open InnerProductSpace RCLike
open scoped ComplexConjugate

private theorem representBidual {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] (g : StrongDual 𝕜 (StrongDual 𝕜 V)) :
    ∃ u : V, (∀ f : StrongDual 𝕜 V, f u = g f) ∧ ‖u‖ ≤ ‖g‖ := by
  let R := toDual 𝕜 V
  let F : StrongDual 𝕜 V := (starL 𝕜 : 𝕜 ≃L⋆[𝕜] 𝕜).toContinuousLinearMap.comp
    (g.comp R.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨R.symm F, ?_, ?_⟩
  · intro f
    obtain ⟨x, rfl⟩ := R.surjective f
    change inner 𝕜 x ((toDual 𝕜 V).symm F) = g (R x)
    rw [← inner_conj_symm, toDual_symm_apply]
    exact star_star (g (R x))
  · rw [R.symm.norm_map]
    apply F.opNorm_le_bound (norm_nonneg g)
    intro x
    change ‖conj (g (R x))‖ ≤ _
    rw [norm_conj]
    exact (g.le_opNorm (R x)).trans_eq (by rw [R.norm_map])

private theorem extendLoad {𝕜 W X : Type*} [RCLike 𝕜] [NormedAddCommGroup W]
    [NormedSpace 𝕜 W] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (E : W →ₗ⋆[𝕜] X) (ℓ : W →L⋆[𝕜] 𝕜) (C : ℝ) (hC : 0 ≤ C)
    (lower : ∀ w, ‖w‖ ≤ C * ‖E w‖) :
    ∃ g : StrongDual 𝕜 X, (∀ w, g (E w) = ℓ w) ∧ ‖g‖ ≤ C * ‖ℓ‖ := by
  have inj : Function.Injective E := by
    intro x y h
    have b := lower (x - y)
    rw [map_sub, h, sub_self, norm_zero, mul_zero] at b
    exact sub_eq_zero.mp (norm_le_zero_iff.mp b)
  let e := LinearEquiv.ofInjective E inj
  let L : E.range →ₗ[𝕜] 𝕜 := ℓ.toLinearMap.comp e.symm.toLinearMap
  have bound (x : E.range) : ‖L x‖ ≤ C * ‖ℓ‖ * ‖x‖ := by
    obtain ⟨w, rfl⟩ := e.surjective x
    change ‖ℓ (e.symm (e w))‖ ≤ C * ‖ℓ‖ * ‖E w‖
    rw [e.symm_apply_apply]
    exact (ℓ.le_opNorm w).trans ((mul_le_mul_of_nonneg_left (lower w)
      (norm_nonneg ℓ)).trans_eq (by ac_rfl))
  obtain ⟨g, hg, ng⟩ := exists_extension_norm_eq E.range (L.mkContinuous _ bound)
  refine ⟨g, ?_, ng.le.trans (L.mkContinuous_norm_le (mul_nonneg hC (norm_nonneg ℓ)) bound)⟩
  intro w
  refine (hg (e w)).trans ?_
  change ℓ (e.symm (e w)) = _
  rw [e.symm_apply_apply]

set_option maxHeartbeats 300000 in
theorem lions : Spec.lionsType := by
  intro 𝕜 V W _ _ _ _ _ _ i _ c α hc hα hi E hE ℓ
  have lower (w : W) : ‖w‖ ≤ c / α * ‖E w‖ := by
    by_cases hw : w = 0
    · simp [hw]
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hw)).mp
    calc
      _ = α * ‖w‖ ^ 2 := by rw [sq]; ac_rfl
      _ ≤ ‖E w (i w)‖ := hE w
      _ ≤ ‖E w‖ * ‖i w‖ := (E w).le_opNorm _
      _ ≤ ‖E w‖ * (c * ‖w‖) := mul_le_mul_of_nonneg_left (hi w) (norm_nonneg _)
      _ = _ := by ac_rfl
  obtain ⟨g, hg, ng⟩ := extendLoad E ℓ _ (div_nonneg hc.le hα.le) lower
  obtain ⟨u, hu, nu⟩ := representBidual g
  have sol (w : W) : E w u = ℓ w := (hu (E w)).trans (hg w)
  refine ⟨⟨u, sol, nu.trans ng⟩, ?_⟩
  constructor
  · rintro ⟨v, hv, uniq⟩ x y h
    have eq : v + (x - y) = v := by
      apply uniq
      intro w
      rw [map_add, map_sub, show E w x = E w y from congrFun h w, sub_self, add_zero, hv]
    exact sub_eq_zero.mp (add_left_cancel (eq.trans (add_zero v).symm))
  · intro sep
    exact ⟨u, sol, fun v hv => sep (funext fun w => (hv w).trans (sol w).symm)⟩

end FourVolumes.EQ01.C07_10
