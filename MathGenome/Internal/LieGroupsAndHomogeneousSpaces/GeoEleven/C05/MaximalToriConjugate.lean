import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.MaximalToriConjugate
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.ConjugateIntoTorusLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpNaturality
import Batteries.Tactic.OpenPrivate

open Set
open scoped ContDiff Manifold

namespace GeoEleven.C05

open private exists_dense_direction from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.ConjugateIntoTorusLie

private theorem isTorus_map {G : Type*} [Group G] [TopologicalSpace G]
    {T : Subgroup G} (hT : IsTorus T) (f : G →* G) (hf : Continuous f) :
    IsTorus (T.map f) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Subgroup.coe_map]
    exact hT.1.image hf
  · rw [Subgroup.coe_map]
    exact hT.2.1.image f hf.continuousOn
  · rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
    apply Subtype.ext
    change f x * f y = f y * f x
    rw [← f.map_mul, ← f.map_mul]
    exact congrArg f (congrArg Subtype.val (hT.2.2 ⟨x, hx⟩ ⟨y, hy⟩))

/-- Conjugate a dense exponential flow in the first torus into the second torus. -/
theorem maximalToriConjugate :
    Specs.GeoEleven.MaximalToriConjugate.maximalToriConjugateType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ T₁ T₂ h₁ h₂
  let I := 𝓘(ℝ, E)
  obtain ⟨X, _, hDense⟩ := exists_dense_direction (E := E) T₁ h₁.1
  obtain ⟨g, hg⟩ := conjugateIntoTorusLie (E := E) T₂ h₂ X
  let e : G ≃* G := MulAut.conj g
  let f : G →* G := e.toMonoidHom
  have hf : ContMDiff I I ∞ f :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  let D : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G :=
    groupHomDifferential (E := E) (F := E) f
  have hDX : D X ∈ Specs.GeoEleven.ClosedDirections.directionsValue T₂ := by
    have hEq : D X = (show GroupLieAlgebra I G from
        Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) g X) := by
      change groupHomDifferential (E := E) (F := E) f X = _
      rw [groupHomDifferential_apply]
      rfl
    rw [hEq]
    exact hg
  -- The preimage is closed and contains the generating flow.
  have hFlow (t : ℝ) : f (Exponential.exp (E := E) (t • X)) ∈ T₂ := by
    have hMap : f (Exponential.exp (E := E) (t • X)) =
        Exponential.exp (E := E) (D (t • X)) :=
      Exponential.map_exp (E := E) (F := E) f hf (t • X)
    rw [hMap, D.map_smul]
    exact hDX t
  have hLe : T₁.map f ≤ T₂ := by
    apply Subgroup.map_le_iff_le_comap.mpr
    exact hDense.trans (closure_minimal
      (by rintro _ ⟨t, rfl⟩; exact hFlow t)
      (h₂.1.1.isClosed.preimage hf.continuous))
  -- Pull the second torus back along the conjugation to use maximality of the first.
  have hInv : ContMDiff I I ∞ (e.symm : G → G) :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hPull : IsTorus (T₂.comap f) := by
    rw [Subgroup.comap_equiv_eq_map_symm' e T₂]
    exact isTorus_map h₂.1 _ hInv.continuous
  have hEq := h₁.2 (T₂.comap f) hPull (Subgroup.map_le_iff_le_comap.mp hLe)
  exact ⟨g, (congrArg (Subgroup.map f) hEq.symm).trans
    (Subgroup.map_comap_eq_self_of_surjective e.surjective T₂)⟩

end GeoEleven.C05
