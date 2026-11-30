import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.NonpermutableLattice
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.Majority
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.Permutability
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Kernels

namespace UniversalAlgebra.NonpermutableLattice

/-- The lattice homomorphism sending `0, 1, 2` to `0, 0, 1`. -/
def lowerCollapse : Hom (latticeAlgebra (Fin 3)) (latticeAlgebra (Fin 2)) :=
  NonpermutableLatticeSpec.lowerCollapseValue

/-- The lattice homomorphism sending `0, 1, 2` to `0, 1, 1`. -/
def upperCollapse : Hom (latticeAlgebra (Fin 3)) (latticeAlgebra (Fin 2)) :=
  NonpermutableLatticeSpec.upperCollapseValue

theorem lowerCollapse_monotone : Monotone lowerCollapse.toFun :=
  Monotone.of_map_sup fun x y => lowerCollapse.map_op' LatticeSymbol.sup ![x, y]

theorem upperCollapse_monotone : Monotone upperCollapse.toFun :=
  Monotone.of_map_sup fun x y => upperCollapse.map_op' LatticeSymbol.sup ![x, y]

theorem lowerCollapse_surjective : Function.Surjective lowerCollapse.toFun := by
  change ∀ y : Fin 2, ∃ x : Fin 3, lowerCollapse.toFun x = y
  decide

theorem upperCollapse_surjective : Function.Surjective upperCollapse.toFun := by
  change ∀ y : Fin 2, ∃ x : Fin 3, upperCollapse.toFun x = y
  decide

/-- The kernel with blocks `{0,1}` and `{2}`. -/
def lowerCongruence : Congruence (latticeAlgebra (Fin 3)) := lowerCollapse.ker

/-- The kernel with blocks `{0}` and `{1,2}`. -/
def upperCongruence : Congruence (latticeAlgebra (Fin 3)) := upperCollapse.ker

theorem forwardComposition :
    lowerCongruence.r 0 1 ∧ upperCongruence.r 1 2 ∧
      Relation.Comp lowerCongruence.r upperCongruence.r 0 2 :=
  ⟨rfl, rfl, ⟨1, rfl, rfl⟩⟩

theorem reverseComposition_fails :
    (∀ x : Fin 3, upperCongruence.r 0 x → x = 0) ∧
      ¬ lowerCongruence.r 0 2 ∧
      ¬ Relation.Comp upperCongruence.r lowerCongruence.r 0 2 := by
  have upperClass : ∀ x : Fin 3, upperCongruence.r 0 x → x = 0 := by
    change ∀ x : Fin 3, upperCollapse.toFun 0 = upperCollapse.toFun x → x = 0
    decide
  have lowerNotRelated : ¬ lowerCongruence.r 0 2 := by
    change ¬ lowerCollapse.toFun 0 = lowerCollapse.toFun 2
    decide
  refine ⟨upperClass, lowerNotRelated, ?_⟩
  rintro ⟨x, hx, hx₂⟩
  exact lowerNotRelated (upperClass x hx ▸ hx₂)

theorem kernels_doNotPermute : ¬ lowerCongruence.Permutes upperCongruence := by
  intro h
  exact reverseComposition_fails.2.2
    ((Congruence.permutes_iff_comp_le lowerCongruence upperCongruence).mp h
      forwardComposition.2.2)

theorem chainCongruenceDistributive : (latticeAlgebra (Fin 3)).CongruenceDistributive :=
  latticeAlgebra_congruenceDistributive (Fin 3)

end UniversalAlgebra.NonpermutableLattice
