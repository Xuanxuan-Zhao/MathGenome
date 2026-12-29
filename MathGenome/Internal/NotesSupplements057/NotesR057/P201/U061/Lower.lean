import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U061.Lower
import MathGenome.Internal.LinearPDE.P201.Common.SpatialInterfaces

open P201 Specs.NotesR057.P201.U059 Specs.NotesR057.P201.U060
namespace NotesR057.P201.U061

/-- R057-P2-01-061. Parseval for the complex coefficients linear in x. -/
private theorem parsevalC {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) (x : H) :
    HasSum (fun i => ‖inner ℂ (e i) x‖ ^ 2) (‖x‖ ^ 2) := by
  simpa [HilbertBasis.repr_apply_apply, Real.rpow_two] using
    lp.hasSum_norm (by norm_num) (e.repr x)

/-- R057-P2-01-061. Dimension over ℂ gives a nontrivial kernel even for k = 0. -/
private theorem kernelVector {V H : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (J : V →ₗ[ℂ] H)
    (e : HilbertBasis ℕ ℂ H) (k : ℕ) (W : Submodule ℂ V)
    (hdim : Module.finrank ℂ W = k + 1) :
    ∃ w : W, w.val ≠ 0 ∧ ∀ i < k, inner ℂ (e i) (J w.val) = 0 := by
  let F : W →ₗ[ℂ] (Fin k → ℂ) := LinearMap.pi fun i =>
    (innerSL ℂ (e i.val)).toLinearMap.comp (J.comp W.subtype)
  have hker : F.ker ≠ ⊥ := by
    intro h
    have hf : Function.Injective F := LinearMap.ker_eq_bot.mp h
    have hle := LinearMap.finrank_le_finrank_of_injective hf
    rw [hdim, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
    exact Nat.not_succ_le_self k hle
  obtain ⟨w, hw, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hn : w.val ≠ 0 := fun hz => hne (Subtype.ext hz)
  have hz (i : ℕ) (hi : i < k) : inner ℂ (e i) (J w.val) = 0 :=
    congrFun (show F w = 0 from hw) ⟨i, hi⟩
  exact ⟨w, hn, hz⟩

/-- R057-P2-01-061. A nonzero vector in the common kernel of the first k
complex coordinates realizes the lower estimate on W. -/
theorem lower : Specs.NotesR057.P201.U061.lowerStatement := by
  intro m Ω A e ev hm energy k W hdim
  obtain ⟨w, hn, hw⟩ := kernelVector (Jℂ Ω).toLinearMap e k W hdim
  have hz : ∀ i < k, coeffC Ω e i (Jℂ Ω w.val) = 0 := hw
  refine ⟨w.val, w.property, hn, hz, ?_⟩
  have hinj : Function.Injective (Jℂ Ω) := by
    intro u v huv
    exact Subtype.ext (P201.hilbertUnderlyingInjective Ω 1 huv)
  have hp : 0 < ‖Jℂ Ω w.val‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h => hn (hinj (h.trans (map_zero (Jℂ Ω)).symm)))
  apply (le_div_iff₀ hp).mpr
  have hs : HasSum (fun i => ‖coeffC Ω e i (Jℂ Ω w.val)‖ ^ 2)
      (‖Jℂ Ω w.val‖ ^ 2) := parsevalC e _
  refine hasSum_le ?_ (hs.mul_left (ev k)) (energy w.val)
  intro i
  rcases lt_or_ge i k with hi | hi
  · simp only [hz i hi, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
  · exact mul_le_mul_of_nonneg_right (hm hi) (sq_nonneg _)

end NotesR057.P201.U061
