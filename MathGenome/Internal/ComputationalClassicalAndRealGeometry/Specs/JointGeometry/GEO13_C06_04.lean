import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CompactEuler

namespace Specs.JointGeometry.GEO13_C06_04

open GEO13_OMin GEO13_Cylinders GEO13_Cells GEO13_EulerIntegral
open _root_.JointGeometry.OrderedRing
open _root_.JointGeometry.Homology.Specs
open scoped BigOperators

universe u v w i

/-- The signed count of the cells of a compatible decomposition contained in a set. -/
noncomputable def signedCellSum {F : Type u} [LinearOrder F] {n : ℕ}
    (X : Set (Fin n → F)) (d : CylindricalDecomposition F n) : ℤ := by
  classical
  exact ∑ᶠ c : d.1, if c.val.carrier ⊆ X then (-1 : ℤ) ^ c.val.dimension else 0

/-- Every definable set has a compatible decomposition, and all such decompositions
give the same value of the geometric Euler characteristic. -/
def cellFormulaStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {n : ℕ} (X : Set (Fin n → F)), Definable E X →
      (∃ d : CylindricalDecomposition F n, IsDefinableDecomposition E d ∧ Compatible d {X}) ∧
      ∀ d : CylindricalDecomposition F n, IsDefinableDecomposition E d → Compatible d {X} →
        eulerCharacteristic X = signedCellSum X d

/-- Finite additivity for pairwise disjoint definable sets, including the empty family. -/
def finiteAdditivityStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {n : ℕ} {ι : Type i} (I : Finset ι) (X : ι → Set (Fin n → F)),
      (∀ j ∈ I, Definable E (X j)) → (I : Set ι).PairwiseDisjoint X →
        eulerCharacteristic (⋃ j ∈ I, X j) = ∑ j ∈ I, eulerCharacteristic (X j)

/-- Cartesian products use the concatenation of the two blocks of coordinates. -/
def multiplicativityStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {m n : ℕ} (X : Set (Fin m → F)) (Y : Set (Fin n → F)),
      Definable E X → Definable E Y →
        eulerCharacteristic (Set.image2 Fin.append X Y) =
          eulerCharacteristic X * eulerCharacteristic Y

/-- Invariance under bijections whose graphs are definable in the expansion. -/
def bijectionInvarianceStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {m n : ℕ} {X : Set (Fin m → F)} {Y : Set (Fin n → F)}
      (f : X ≃ Y), DefinableMap E (fun x => (f x).val) →
        eulerCharacteristic X = eulerCharacteristic Y

/-- A pure ordered-field decomposition of a semialgebraic set gives the same
geometric Euler characteristic in every o-minimal expansion of the field. -/
def semialgebraicDecompositionStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    {n : ℕ} (X : Set (Fin n → F)), IsSemialgebraic X →
      ∃ d : CylindricalDecomposition F n,
        IsDefinableDecomposition (pureExpansion F) d ∧ Compatible d {X} ∧
        eulerCharacteristic X = signedCellSum X d ∧
        ∀ E : Expansion.{u,v,w} F, IsDefinableDecomposition E d

/-- Over the real numbers the invariant agrees with the ordinary singular Euler
characteristic of a compact semialgebraic set. -/
def compactComparisonStatement : Prop :=
  ∀ {n : ℕ} (X : Set (Fin n → ℝ)), IsCompact X → IsSemialgebraic X →
    ∀ (k : Type i) [Field k],
      ∃ h : FiniteType k (fun j : ℕ => H k (TopCat.of X) (j : ℤ)),
        eulerCharacteristic X = ordinaryEuler k (TopCat.of X) h

end Specs.JointGeometry.GEO13_C06_04
