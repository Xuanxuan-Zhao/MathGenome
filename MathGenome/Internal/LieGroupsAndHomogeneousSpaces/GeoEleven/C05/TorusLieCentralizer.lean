import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactTorusClosure
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.TorusLieCentralizer
import Mathlib.Algebra.Lie.Abelian

open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.TorusLieCentralizer

theorem maximalTorus_lieCentralizer : maximalTorus_lieCentralizerType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ T hT
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  obtain ⟨L, hL, hAb, hImage⟩ := torus_eq_exp_lieSubalgebra (E := E) T hT.1
  have hCentralizes (X : GroupLieAlgebra 𝓘(ℝ, E) G) :
      (∀ Y ∈ L, ⁅X, Y⁆ = 0) ↔ X ∈ L := by
    refine ⟨fun hX => ?_, fun hX Y hY => hAb X hX Y hY⟩
    let A := LieSubalgebra.lieSpan ℝ _ (insert X (L : Set _))
    have hA : IsLieAbelian A := by
      apply LieSubalgebra.isLieAbelian_lieSpan_iff.mpr
      intro U hU V hV
      rcases Set.mem_insert_iff.mp hU with hUX | hUL
      · rw [hUX]
        rcases Set.mem_insert_iff.mp hV with hVX | hVL
        · rw [hVX, lie_self]
        · exact hX V hVL
      · rcases Set.mem_insert_iff.mp hV with hVX | hVL
        · rw [hVX]
          calc
            ⁅U, X⁆ = -⁅X, U⁆ := (lie_skew U X).symm
            _ = 0 := (congrArg Neg.neg (hX U hUL)).trans (neg_zero)
        · exact hAb U hUL V hVL
    have hA' : ∀ U ∈ A, ∀ V ∈ A, ⁅U, V⁆ = 0 := by
      intro U hU V hV
      exact congrArg Subtype.val (hA.trivial ⟨U, hU⟩ ⟨V, hV⟩)
    obtain ⟨S, M, hS, hTorus, hM, hAM, _, _⟩ := exists_torus_expClosure (E := E) A hA'
    have hTS : T ≤ S := by
      intro g hg
      change g ∈ (T : Set G) at hg
      rw [hImage] at hg
      obtain ⟨Y, hY, rfl⟩ := hg
      change Exponential.exp (E := E) Y ∈ (S : Set G)
      rw [hS]
      exact subset_closure ⟨Y, LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem X hY), rfl⟩
    have hST := hT.2 S hTorus hTS
    have hXM : X ∈ M := hAM (LieSubalgebra.subset_lieSpan (Set.mem_insert X _))
    change X ∈ (M : Set _) at hXM
    rw [hM, hST, ← hL] at hXM
    exact hXM
  refine ⟨L, hL, hCentralizes, ?_⟩
  intro B hB hLB
  exact le_antisymm (fun X hX => (hCentralizes X).mp (fun Y hY => hB X hX Y (hLB hY))) hLB

end GeoEleven
