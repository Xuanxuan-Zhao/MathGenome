import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.LocalNakayama
import Mathlib.Algebra.Algebra.Tower
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nakayama

namespace KTheoryFoundations.LocalNakayama

variable (R M : Type*) [CommRing R] [IsLocalRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]

local notation "𝔪" => IsLocalRing.maximalIdeal R
local notation "𝔪M" => (𝔪 • (⊤ : Submodule R M))

/-- The zero-module form of local Nakayama's lemma. -/
theorem eq_zero (h : 𝔪M = ⊤) : Subsingleton M := by
  have htop : (⊤ : Submodule R M) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot 𝔪 ⊤ Module.Finite.fg_top h.ge
      (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  have hzero (x : M) : x = 0 := by
    have hx : x ∈ (⊤ : Submodule R M) := Submodule.mem_top
    simpa only [htop, Submodule.mem_bot] using hx
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

/-- Any family lifting a spanning family of the reduction modulo the maximal ideal spans. -/
theorem generators_lift (ι : Type*) (g : ι → M ⧸ 𝔪M) (x : ι → M)
    (h_lift : ∀ i, Submodule.mkQ 𝔪M (x i) = g i)
    (h_span : Submodule.span (R ⧸ 𝔪) (Set.range g) = ⊤) :
    Submodule.span R (Set.range x) = ⊤ := by
  let N := Submodule.span R (Set.range x)
  have h_span_R : Submodule.span R (Set.range g) = ⊤ := by
    rw [← Submodule.restrictScalars_span R (R ⧸ 𝔪) Ideal.Quotient.mk_surjective,
      h_span, Submodule.restrictScalars_top]
  have h_map : N.map (Submodule.mkQ 𝔪M) = ⊤ := by
    change (Submodule.span R (Set.range x)).map (Submodule.mkQ 𝔪M) = ⊤
    rw [Submodule.map_span, ← Set.range_comp]
    simpa only [Function.comp_def, h_lift] using h_span_R
  have h_sup : N ⊔ 𝔪M = ⊤ := by
    rw [sup_comm]
    exact (Submodule.map_mkQ_eq_top _ _).mp h_map
  have h_quotient : 𝔪 • (⊤ : Submodule R (M ⧸ N)) = ⊤ := by
    have h_map := congrArg (Submodule.map N.mkQ) h_sup
    simpa only [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq,
      Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ] using h_map
  exact Submodule.Quotient.subsingleton_iff.mp (eq_zero R (M ⧸ N) h_quotient)

end KTheoryFoundations.LocalNakayama
