import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.TorusExtension
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ClosedSubgroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AbelianExponential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpNaturality
import Mathlib.Data.Nat.Find

open scoped ContDiff Manifold

namespace GeoEleven

universe u v

variable {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

set_option linter.overlappingInstances false in
/-- The embedded tangent subspace of a torus determines it by exponentiation. -/
private theorem torus_exists_tangentSubspace (T : Subgroup G) (hT : IsTorus T) :
    ∃ A : Submodule ℝ E,
      (∀ X : E, X ∈ A ↔ ∀ t : ℝ, Exponential.exp (G := G) (t • X) ∈ T) ∧
      (∀ x ∈ T, ∃ X ∈ A, Exponential.exp (G := G) X = x) := by
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  obtain ⟨L, hL, c, m, g, hi, ⟨e, he⟩, _⟩ :=
    closedSubgroup.{u, v, 0, 0, 0} (E := E) T hT.isClosed
  let A : Submodule ℝ E := L.toSubmodule
  let : ChartedSpace A T := c
  let : IsManifold 𝓘(ℝ, A) ∞ T := m
  let : LieGroup 𝓘(ℝ, A) ∞ T := g
  let : CommGroup T := { (inferInstance : Group T) with mul_comm := hT.2.2 }
  let : ConnectedSpace T := ((isTorus_iff_isTorusGroup T).mp hT).2.1
  let : SecondCountableTopology T := by
    change SecondCountableTopology (↥(T : Set G))
    infer_instance
  refine ⟨A, ?_, ?_⟩
  · intro X
    change X ∈ (L : Set (GroupLieAlgebra 𝓘(ℝ, E) G)) ↔
      X ∈ ClosedDirections.directions (E := E) T
    rw [hL]
  · intro x hx
    obtain ⟨f, hf, _, hSurj, _⟩ := AbelianExponential.exists_expHom (E := A) (G := T)
    obtain ⟨v, hv⟩ := hSurj ⟨x, hx⟩
    let X : TangentSpace 𝓘(ℝ, A) (1 : T) := v.toAdd
    have hExp : Exponential.exp X = (⟨x, hx⟩ : T) :=
      (hf X).symm.trans hv
    refine ⟨(e X).val, (e X).property, ?_⟩
    have hMap := Exponential.map_exp (E := A) (F := E) T.subtype hi.1.1 X
    rw [← he X] at hMap
    exact hMap.symm.trans (congrArg T.subtype hExp)

/-- In a compact connected Lie group, every torus extends to a maximal torus. -/
theorem exists_maximalTorus_containing :
    Specs.GeoEleven.TorusExtension.exists_maximalTorus_containingType := by
  classical
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ S hS
  change IsTorus S at hS
  let P : ℕ → Prop := fun n =>
    ∃ (T : Subgroup G) (A : Submodule ℝ E), S ≤ T ∧ IsTorus T ∧
      (∀ X : E, X ∈ A ↔ ∀ t : ℝ, Exponential.exp (G := G) (t • X) ∈ T) ∧
      Module.finrank ℝ A = n
  obtain ⟨A, hA, _⟩ := torus_exists_tangentSubspace (E := E) S hS
  have hStart : P (Module.finrank ℝ A) := ⟨S, A, le_rfl, hS, hA, rfl⟩
  obtain ⟨T, B, hST, hT, hB, hDim⟩ :=
    Nat.findGreatest_spec (P := P) A.finrank_le hStart
  change ∃ T : Subgroup G, S ≤ T ∧ IsMaximalTorus T
  refine ⟨T, hST, hT, ?_⟩
  intro U hU hTU
  obtain ⟨C, hC, hExpU⟩ := torus_exists_tangentSubspace (E := E) U hU
  have hBC : B ≤ C := fun X hX => (hC X).mpr fun t => hTU ((hB X).mp hX t)
  have hBound : Module.finrank ℝ C ≤ Module.finrank ℝ B := by
    rw [hDim]
    exact Nat.le_findGreatest (P := P) C.finrank_le ⟨U, C, hST.trans hTU, hU, hC, rfl⟩
  have hEq : B = C := Submodule.eq_of_le_of_finrank_le hBC hBound
  apply le_antisymm _ hTU
  intro x hx
  obtain ⟨X, hX, rfl⟩ := hExpU x hx
  simpa only [one_smul] using (hB X).mp (hEq.symm ▸ hX) 1

end GeoEleven
