import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TraceChoice
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TamePart
import Mathlib.LinearAlgebra.LinearIndependent.Basic

namespace JointFoundations.FND03.Valued
open Ramification
universe u v

private theorem nonzero_combination {G F ι : Type*} [Group G] [Field F] [Fintype ι]
    (χ : ι → G →* F) (hi : Function.Injective χ) (c : ι → F) (j : ι) (hj : c j ≠ 0) :
    ∃ a : G, ∑ i, c i * χ i a ≠ 0 := by
  by_contra! h
  apply hj
  apply Fintype.linearIndependent_iff.mp ((linearIndependent_monoidHom G F).comp χ hi) c _ j
  funext a
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    Pi.zero_apply] using h a

set_option maxHeartbeats 900000 in
theorem trace_choice : Laws.trace_choice.{u,v} := by
  classical
  intro K _ L _ _ _ _ A B h hh ht d hd
  obtain ⟨_, _, _, _, P, hP, hbot, _⟩ := tame_part.{u,v,0,0} h hh
  have hv := invariant h hh
  let r (σ : L ≃ₐ[K] L) (a : Lˣ) : B :=
    ⟨σ a / (a : L), (mem_iff_value_nonneg B _).mpr (ratioVal hv σ a).ge⟩
  let χ (σ : L ≃ₐ[K] L) : Lˣ →* Residue B :=
    (Units.coeHom _).comp (ratio σ hv)
  have hr (σ : L ≃ₐ[K] L) (a : Lˣ) :
      χ σ a = IsLocalRing.residue B (r σ a) := residue_integral B (r σ a)
  have hi : Function.Injective χ := by
    intro σ τ e
    have hm : σ * τ⁻¹ ∈ P := by
      apply (hP _).mpr
      intro x hx
      obtain ⟨y,rfl⟩ := τ.surjective x
      have hy : y ≠ 0 := by simpa using hx
      let a := Units.mk0 y hy
      have he : residue B (r σ a) = residue B (r τ a) :=
        DFunLike.congr_fun e a
      have hp := (residue_eq_iff B _ _).mp he
      change 0 < value B (σ y / y - τ y / y) at hp
      have hn := mt (value_eq_top_iff B y).mp hy
      rw [← WithTop.add_lt_add_iff_right hn, zero_add, ← value_mul, sub_mul,
        div_mul_cancel₀ _ hy, div_mul_cancel₀ _ hy] at hp
      change value B (τ y) < value B (σ (τ.symm (τ y)) - τ y)
      rwa [τ.symm_apply_apply, hv τ y]
    rw [hbot ht, Subgroup.mem_bot] at hm
    exact mul_inv_eq_one.mp hm
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ
    (fun σ => value B (d σ)) Finset.univ_nonempty
  have hmin (σ) := hj σ (Finset.mem_univ σ)
  let c (σ : L ≃ₐ[K] L) : B := ⟨d σ / d j, by
    rw [← B.valuation_le_one_iff, map_div₀, div_le_one₀ (by
      rw [zero_lt_iff]; simp [hd])]
    exact (value_le_iff B _ _).mp (hmin σ)⟩
  have hc : c j = 1 := Subtype.ext (div_self (hd j))
  obtain ⟨a,ha⟩ := nonzero_combination χ hi (fun σ => IsLocalRing.residue B (c σ))
    j (by simp [hc])
  refine ⟨a,j,a.ne_zero,hmin,?_⟩
  let s : B := ∑ σ, c σ * r σ a
  have hs : value B s = 0 := by
    apply (residue_ne_zero_iff B _).mp
    rw [residue_integral]
    simpa only [s, map_sum, map_mul, hr] using ha
  have eq : (∑ σ : L ≃ₐ[K] L, σ (a : L) * d σ) = (s : L) * ((a : L) * d j) := by
    change _ = B.subtype s * _
    dsimp only [s]
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    change _ = (d σ / d j * (σ (a : L) / (a : L))) * _
    rw [mul_comm (↑a : L), mul_mul_mul_comm, div_mul_cancel₀ _ (hd j),
      div_mul_cancel₀ _ a.ne_zero, mul_comm]
  rw [eq, value_mul, hs, zero_add, value_mul]

end JointFoundations.FND03.Valued
