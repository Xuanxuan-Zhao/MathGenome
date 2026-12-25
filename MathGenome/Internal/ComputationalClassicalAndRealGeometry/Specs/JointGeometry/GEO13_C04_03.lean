import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_DimensionRules

namespace Specs.JointGeometry.GEO13_C04_03

open GEO13_OMin GEO13_Dimension GEO13_DimensionRules Set

universe u v w

/-- The dimension rules for definable sets in an o-minimal expansion. -/
def dimensionRulesStatement : Prop :=
  intrinsicDimensionEmptyStatement.{u,v,w,0} ∧
  intrinsicDimensionDecompositionStatement.{u,v,w} ∧
  intrinsicDimensionBijectionStatement.{u,v,w} ∧
  intrinsicDimensionImageStatement.{u,v,w} ∧
  intrinsicDimensionFiniteUnionStatement.{u,v,w}

/-- All fiber-dimension strata are definable, and the nonempty strata of
natural fiber dimension satisfy the dimension formula. -/
def familyDimensionStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {m n : ℕ} (A : Set ((Fin m ⊕ Fin n) → F)), Definable E A →
      (∀ d : WithBot ℕ, Definable E {x | intrinsicDimension E (familyFiber A x) = d}) ∧
      ∀ d : ℕ,
        let S := {x | intrinsicDimension E (familyFiber A x) = (d : WithBot ℕ)}
        S.Nonempty →
          intrinsicDimension E (restrictFamily A S) = intrinsicDimension E S + (d : WithBot ℕ)

/-- The strata of a definable map, taken in its whole target, and the
dimension formula for their inverse images in the original domain coordinates. -/
def mapDimensionStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {m n : ℕ} {X : Set (Fin n → F)} (f : X → Fin m → F), DefinableMap E f →
      (∀ d : WithBot ℕ, Definable E {y | intrinsicDimension E (mapFiber f y) = d}) ∧
      ∀ d : ℕ,
        let S := {y | intrinsicDimension E (mapFiber f y) = (d : WithBot ℕ)}
        S.Nonempty →
          intrinsicDimension E {x | ∃ a : X, a.val = x ∧ f a ∈ S} =
            intrinsicDimension E S + (d : WithBot ℕ)

end Specs.JointGeometry.GEO13_C04_03
