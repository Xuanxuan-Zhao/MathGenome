import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.ComplexLieBaseChange
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.TransportLieRoots
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.RootForm

namespace GeoEleven.TransportLieRoots

open Specs.GeoEleven.D02.TransportLieRoots (TransportsRoots)
open LieAlgebrasAndRepresentations

universe u v

section Complex

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]
variable {M : Type v} [LieRing M] [LieAlgebra ℂ M]

/-- Pull back weights by the inverse of the restricted Lie isomorphism. -/
def transportWeight (e : L ≃ₗ⁅ℂ⁆ M) (H : LieSubalgebra ℂ L) (K : LieSubalgebra ℂ M)
    (h : H.map (e : L →ₗ⁅ℂ⁆ M) = K) : Module.Dual ℂ H ≃ₗ[ℂ] Module.Dual ℂ K :=
  Specs.GeoEleven.D02.TransportLieRoots.transportWeight e H K h

theorem rootSpace_map (e : L ≃ₗ⁅ℂ⁆ M) (H : LieSubalgebra ℂ L) (K : LieSubalgebra ℂ M)
    (h : H.map (e : L →ₗ⁅ℂ⁆ M) = K) (α : Module.Dual ℂ H) :
    (rootSpace H α).map e.toLinearEquiv.toLinearMap =
      rootSpace K (transportWeight e H K h α) := by
  let c := e.ofSubalgebras H K h
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Submodule.mem_map, mem_rootSpace]
  constructor
  · rintro ⟨z, hz, heq⟩ k
    obtain ⟨t, rfl⟩ := c.surjective k
    change e z = e x at heq
    have hzx := e.injective heq
    subst z
    change ⁅e (t : L), e x⁆ = α (c.symm (c t)) • e x
    rw [c.symm_apply_apply, ← e.map_lie, (mem_rootSpace H α x).mp hz t, map_smul]
  · intro hy
    refine ⟨x, (mem_rootSpace H α x).mpr ?_, rfl⟩
    intro t
    apply e.injective
    change e ⁅(t : L), x⁆ = e (α t • x)
    rw [e.map_lie, map_smul]
    have ht := hy (c t)
    change ⁅e (t : L), e x⁆ = α (c.symm (c t)) • e x at ht
    rwa [c.symm_apply_apply] at ht

private theorem rootEquiv (e : L ≃ₗ⁅ℂ⁆ M) (H : LieSubalgebra ℂ L) (K : LieSubalgebra ℂ M)
    (h : H.map (e : L →ₗ⁅ℂ⁆ M) = K) :
    ∃ F : rootSet H ≃ rootSet K, ∀ α : rootSet H, (F α).val = transportWeight e H K h α.val := by
  let d := transportWeight e H K h
  have hd (α : Module.Dual ℂ H) : α ∈ rootSet H ↔ d α ∈ rootSet K := by
    change (α ≠ 0 ∧ rootSpace H α ≠ ⊥) ↔ (d α ≠ 0 ∧ rootSpace K (d α) ≠ ⊥)
    have hzero : d α = 0 ↔ α = 0 := by
      rw [← d.map_zero, d.injective.eq_iff]
    refine and_congr (not_congr hzero.symm) (not_congr ?_)
    change rootSpace H α = ⊥ ↔ rootSpace K (transportWeight e H K h α) = ⊥
    rw [← rootSpace_map e H K h α, Submodule.map_eq_bot_iff]
  exact ⟨d.toEquiv.subtypeEquiv hd, fun _ => rfl⟩

private theorem coroot_map [FiniteDimensional ℂ L] [FiniteDimensional ℂ M]
    (hsL : IsSemisimple ℂ L) (hsM : IsSemisimple ℂ M)
    (e : L ≃ₗ⁅ℂ⁆ M) (H : LieSubalgebra ℂ L) (K : LieSubalgebra ℂ M)
    (h : H.map (e : L →ₗ⁅ℂ⁆ M) = K) (hH : IsMaximalToral H) (hK : IsMaximalToral K)
    (α : Module.Dual ℂ H) :
    (e.ofSubalgebras H K h) (killingCoroot H α) =
      killingCoroot K (transportWeight e H K h α) := by
  let c := e.ofSubalgebras H K h
  let β := transportWeight e H K h α
  have hdual : c (tAlpha H α) = tAlpha K β := by
    apply tAlpha_unique hsM K hK β
    intro k
    obtain ⟨t, rfl⟩ := c.surjective k
    change _root_.killingForm ℂ M (e (tAlpha H α : L)) (e (t : L)) =
      α (c.symm (c t))
    rw [LieAlgebra.killingForm_of_equiv_apply, c.symm_apply_apply]
    exact tAlpha_pairing hsL H hH α t
  have hnorm : rootForm K β β = rootForm H α α := by
    rw [rootForm_apply, rootForm_apply, ← hdual]
    exact LieAlgebra.killingForm_of_equiv_apply e _ _
  change c (killingCoroot H α) = killingCoroot K β
  rw [killingCoroot_eq, killingCoroot_eq, map_smul, hnorm, hdual]

end Complex

theorem transportsRoots
    {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {M : Type v} [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ M]
    (hsL : IsSemisimple ℂ L) (hsM : IsSemisimple ℂ M)
    (e : L ≃ₗ⁅ℂ⁆ M) (H : LieSubalgebra ℂ L) (K : LieSubalgebra ℂ M)
    (h : H.map (e : L →ₗ⁅ℂ⁆ M) = K) (hH : IsMaximalToral H) (hK : IsMaximalToral K) :
    TransportsRoots e H K h where
  weightSpace := rootSpace_map e H K h
  roots := rootEquiv e H K h
  killing := LieAlgebra.killingForm_of_equiv_apply e
  coroot := coroot_map hsL hsM e H K h hH hK

theorem transportsComplexifiedRoots
    {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    {M : Type v} [LieRing M] [LieAlgebra ℝ M] [FiniteDimensional ℝ M]
    (hsL : IsSemisimple ℂ (Complexification L)) (hsM : IsSemisimple ℂ (Complexification M))
    (f : L ≃ₗ⁅ℝ⁆ M) (H : LieSubalgebra ℂ (Complexification L))
    (K : LieSubalgebra ℂ (Complexification M))
    (h : H.map (Complexification.mapEquiv f : Complexification L →ₗ⁅ℂ⁆ Complexification M) = K)
    (hH : IsMaximalToral H) (hK : IsMaximalToral K) :
    TransportsRoots (Complexification.mapEquiv f) H K h :=
  transportsRoots hsL hsM (Complexification.mapEquiv f) H K h hH hK

end GeoEleven.TransportLieRoots
