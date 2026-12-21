import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.SimpleHighestWeights
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.HighestWeightClassification
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

noncomputable section

namespace GeoEleven.D03.SimpleHighestWeights

open Specs.GeoEleven.D03.SimpleHighestWeights
open Specs.LieAlgebrasAndRepresentations.RootDecomposition
open Specs.LieAlgebrasAndRepresentations.SolvableRadical (IsSemisimple_value)
open Specs.LieAlgebrasAndRepresentations.VermaModules
open Specs.LieAlgebrasAndRepresentations.VermaWeightsUniversal (inducedLieRingModule inducedLieModule)
open Specs.LieAlgebrasAndRepresentations.SerreRelations (simple)
open Specs.LieAlgebrasAndRepresentations.SimpleHighestWeightQuotient
open LieAlgebrasAndRepresentations.SimpleHighestWeightQuotient
  (simple_quotient highest_weight_iff_positive highest_weight_eq_of_equiv highest_weight_surjects)
open LieAlgebrasAndRepresentations.HighestWeightClassification
  (finite_simple_classification simple_quotients_equiv_iff)

universe u v w

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]
variable {V : Type v} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
variable {W : Type w} [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]

local instance {H : LieSubalgebra ℂ L} {φ : Direction H}
    {χ : U (borel_value H φ) →ₐ[ℂ] ℂ} :
    LieRingModule L (induced_value H φ χ) := inducedLieRingModule H φ χ

local instance {H : LieSubalgebra ℂ L} {φ : Direction H}
    {χ : U (borel_value H φ) →ₐ[ℂ] ℂ} :
    LieModule ℂ L (induced_value H φ χ) := inducedLieModule H φ χ

private theorem raising_vectors_exist (H : LieSubalgebra ℂ L) (φ : Direction H) :
    ∃ e : simple H φ → L, RaisingVectors H φ e := by
  classical
  have hex (i : simple H φ) : ∃ x ∈ rootSpace_value H i.val, x ≠ 0 := by
    by_contra! h
    exact i.property.1.1.2 (le_bot_iff.mp fun x hx => (Submodule.mem_bot ℂ).mpr (h x hx))
  choose e he hne using hex
  exact ⟨e, fun i => ⟨he i, hne i⟩⟩

omit [LieAlgebra ℂ L] [LieModule ℂ L V] in
private theorem eq_top_of_nonzero_mem [IsSimpleOrder (LieSubmodule ℂ L V)]
    {N : LieSubmodule ℂ L V} {x : V} (hx : x ≠ 0) (hxN : x ∈ N) : N = ⊤ := by
  apply (eq_bot_or_eq_top N).resolve_left
  intro h
  exact hx ((LieSubmodule.mem_bot _).mp (h ▸ hxN))

private theorem highest_of_equations [IsSimpleOrder (LieSubmodule ℂ L V)]
    {H : LieSubalgebra ℂ L} {φ : Direction H}
    {e : simple H φ → L} (he : RaisingVectors H φ e)
    {lam : Module.Dual ℂ H} {x : V} (hx : x ≠ 0) (h : HighestEquations H φ lam x) :
    IsHighestWeight e lam x :=
  ⟨hx, h.1, fun i => h.2 i.val i.property.1.2 (e i) (he i).1,
    eq_top_of_nonzero_mem hx (LieSubmodule.subset_lieSpan (Set.mem_singleton x))⟩

private theorem equations_of_highest [FiniteDimensional ℂ L]
    (hss : IsSemisimple_value ℂ L) (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (φ : Direction H) {e : simple H φ → L} (he : RaisingVectors H φ e)
    {lam : Module.Dual ℂ H} {x : V} (h : IsHighestWeight e lam x) :
    HighestEquations H φ lam x := by
  obtain ⟨_, hweight, hkill, _⟩ :=
    (highest_weight_iff_positive hss H φ e he V lam x).mp h
  refine ⟨hweight, fun α hα z hz => ?_⟩
  exact hkill ⟨z, LieSubalgebra.subset_lieSpan ⟨α, hα, hz⟩⟩

private theorem map_equations {H : LieSubalgebra ℂ L} {φ : Direction H}
    {lam : Module.Dual ℂ H} {x : V} (f : V →ₗ⁅ℂ,L⁆ W) (h : HighestEquations H φ lam x) :
    HighestEquations H φ lam (f x) := by
  constructor
  · intro a
    rw [← f.map_lie, h.1 a, map_smul]
  · intro α hα z hz
    rw [← f.map_lie, h.2 α hα z hz, map_zero]

private theorem equations_smul {H : LieSubalgebra ℂ L} {φ : Direction H}
    {lam : Module.Dual ℂ H} {x : V} (h : HighestEquations H φ lam x) (c : ℂ) :
    HighestEquations H φ lam (c • x) := by
  constructor
  · intro a
    rw [lie_smul, h.1 a, smul_comm]
  · intro α hα z hz
    rw [lie_smul, h.2 α hα z hz, smul_zero]

private theorem scalar_endomorphism [FiniteDimensional ℂ V]
    [IsSimpleOrder (LieSubmodule ℂ L V)] {x : V} (hx : x ≠ 0)
    (f : V →ₗ⁅ℂ,L⁆ V) : ∃ c : ℂ, ∀ y, f y = c • y := by
  let : Nontrivial V := nontrivial_of_ne _ _ hx
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f.toLinearMap
  obtain ⟨z, hz, hzne⟩ := hc.exists_hasEigenvector
  let g := f - c • (LieModuleHom.id : V →ₗ⁅ℂ,L⁆ V)
  have hmem (y : V) : y ∈ g.ker ↔ f y = c • y := by
    rw [LieModuleHom.mem_ker]
    change f y - c • y = 0 ↔ _
    exact sub_eq_zero
  have ht := eq_top_of_nonzero_mem hzne ((hmem z).mpr (Module.End.mem_eigenspace_iff.mp hz))
  exact ⟨c, fun y => (hmem y).mp (ht ▸ LieSubmodule.mem_top y)⟩

theorem simple_highest_weight : simple_highest_weight_type.{u,v} := by
  intro L _ _ _ hss H _ φ hφ V _ _ _ _ _ _
  obtain ⟨lam, ⟨χ, hχ, ⟨i⟩⟩, _⟩ := finite_simple_classification hss H φ hφ V
  obtain ⟨e, he⟩ := raising_vectors_exist H φ
  have hq := (simple_quotient hss H φ hφ lam.val χ hχ e he).2
  let x := i.symm (quotientHighestVector H φ χ)
  have hx : x ≠ 0 := fun h => hq.1 (i.symm.injective (h.trans (map_zero i.symm).symm))
  have hx_eq : HighestEquations H φ lam.val x :=
    map_equations (i.symm : _ →ₗ⁅ℂ,L⁆ V) (equations_of_highest hss H φ he hq)
  refine ⟨lam.val, x, hx, hx_eq, lam.property, ?_, ?_⟩
  · intro mu y hy hy_eq
    exact highest_weight_eq_of_equiv hss H φ hφ e he V _ mu lam.val y _
      (highest_of_equations he hy hy_eq) hq i
  · intro y
    constructor
    · intro hy_eq
      by_cases hy : y = 0
      · exact ⟨0, by simp [hy]⟩
      obtain ⟨p, ⟨hp, _⟩, _⟩ :=
        highest_weight_surjects hss H φ hφ lam.val χ hχ e he V y
          (highest_of_equations he hy hy_eq)
      obtain ⟨c, hc⟩ := scalar_endomorphism hx ((i.symm : _ →ₗ⁅ℂ,L⁆ V).comp p)
      have hxy : x = c • y := by
        change (i.symm : _ →ₗ⁅ℂ,L⁆ V) (quotientHighestVector H φ χ) = c • y
        simpa only [LieModuleHom.comp_apply, hp] using hc y
      have hc0 : c ≠ 0 := fun h => hx (by simpa [h] using hxy)
      exact ⟨c⁻¹, by rw [hxy, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
    · rintro ⟨c, rfl⟩
      exact equations_smul hx_eq c

private theorem model_of_highest [FiniteDimensional ℂ L]
    (hss : IsSemisimple_value ℂ L) (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (φ : Direction H) (hφ : Regular H φ)
    [FiniteDimensional ℂ V] [IsSimpleOrder (LieSubmodule ℂ L V)]
    (lam : Module.Dual ℂ H) (x : V) (hx : x ≠ 0) (hx_eq : HighestEquations H φ lam x) :
    ∃ χ : U (borel_value H φ) →ₐ[ℂ] ℂ, IsWeightCharacter H φ lam χ ∧
      Nonempty (V ≃ₗ⁅ℂ,L⁆ simpleQuotient_value H φ χ) := by
  obtain ⟨mu, ⟨χ, hχ, ⟨i⟩⟩, _⟩ := finite_simple_classification hss H φ hφ V
  obtain ⟨e, he⟩ := raising_vectors_exist H φ
  have hq := (simple_quotient hss H φ hφ mu.val χ hχ e he).2
  have h := highest_weight_eq_of_equiv hss H φ hφ e he V _ lam mu.val x _
    (highest_of_equations he hx hx_eq) hq i
  exact ⟨χ, h.symm ▸ hχ, ⟨i⟩⟩

theorem simple_equiv_iff_highest_weight_eq : simple_equiv_iff_highest_weight_eq_type.{u,v,w} := by
  intro L _ _ _ hss H _ φ hφ V _ _ _ _ _ _ W _ _ _ _ _ _ lam mu x y hx hx_eq hy hy_eq
  obtain ⟨χ, hχ, ⟨i⟩⟩ := model_of_highest hss H φ hφ lam x hx hx_eq
  obtain ⟨ψ, hψ, ⟨j⟩⟩ := model_of_highest hss H φ hφ mu y hy hy_eq
  rw [← simple_quotients_equiv_iff hss H φ hφ lam mu χ ψ hχ hψ]
  exact ⟨fun ⟨k⟩ => ⟨(i.symm.trans k).trans j⟩, fun ⟨k⟩ => ⟨(i.trans k).trans j.symm⟩⟩

end GeoEleven.D03.SimpleHighestWeights
