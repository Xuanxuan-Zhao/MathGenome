import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.ElementInTorus
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactExpOnto
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactTorusClosure
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusExtension

open scoped ContDiff Manifold

namespace GeoEleven

/-- The closure of the one-parameter subgroup of a logarithm of `g` is a torus
containing `g`. -/
theorem exists_torus_containing_element :
    Specs.GeoEleven.ElementInTorus.exists_torus_containing_elementType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ g
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨X, hX⟩ := CompactExpOnto.exp_surjective (E := E) g
  have hγ := Exponential.gamma_hasInitialVelocity X
  let f : Multiplicative ℝ →* G :=
    { toFun := fun t => Exponential.gamma X t.toAdd
      map_one' := hγ.2.1
      map_mul' := fun s t => hγ.2.2.1 s.toAdd t.toAdd }
  have hConnected : IsConnected (f.range : Set G) := by
    rw [MonoidHom.coe_range]
    exact isConnected_range (α := ℝ) (f := Exponential.gamma X) hγ.1.continuous
  have hComm : ∀ x y : f.range, x * y = y * x := by
    intro ⟨x, ⟨s, hs⟩⟩ ⟨y, ⟨t, ht⟩⟩
    apply Subtype.ext
    change x * y = y * x
    rw [← hs, ← ht, ← f.map_mul, ← f.map_mul, mul_comm s t]
  refine ⟨f.range.topologicalClosure, isTorus_topologicalClosure f.range hConnected hComm, ?_⟩
  exact Subgroup.le_topologicalClosure f.range ⟨Multiplicative.ofAdd 1, hX⟩

/-- Applying torus extension gives a maximal torus containing the element. -/
theorem exists_maximalTorus_containing_element :
    Specs.GeoEleven.ElementInTorus.exists_maximalTorus_containing_elementType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ g
  obtain ⟨S, hS, hg⟩ := exists_torus_containing_element (E := E) g
  obtain ⟨T, hST, hT⟩ := exists_maximalTorus_containing (E := E) S hS
  exact ⟨T, hT, hST hg⟩

end GeoEleven
