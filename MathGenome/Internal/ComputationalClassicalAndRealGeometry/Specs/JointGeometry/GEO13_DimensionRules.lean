import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Dimension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cells

namespace Specs.JointGeometry.GEO13_DimensionRules

open GEO13_OMin GEO13_Dimension GEO13_Cells GEO13_Cylinders GEO13_RCF Set

universe u v w

def intrinsicDimensionLeAmbientStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F),
    IsOMinimal E → ∀ {n : ℕ} (X : Set (Fin n → F)),
      intrinsicDimension E X ≤ (n : WithBot ℕ)

def intrinsicDimensionAttainedStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F),
    IsOMinimal E → ∀ {n : ℕ} {X : Set (Fin n → F)}, X.Nonempty →
      ∃ d : ℕ, IsGreatest {k | AdmitsDefinableInjection E X k} d ∧
        intrinsicDimension E X = (d : WithBot ℕ)

def intrinsicDimensionCellStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F),
    IsOMinimal E → ∀ {n : ℕ} (D : CylindricalDecomposition F n),
      IsDefinableDecomposition E D → ∀ c : D.1,
        intrinsicDimension E c.val.carrier = (c.val.dimension : WithBot ℕ)

def intrinsicDimensionFiniteUnionStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F),
    IsOMinimal E → ∀ {n : ℕ} (S : Set (Set (Fin n → F))), S.Finite →
      (∀ X ∈ S, Definable E X) →
      intrinsicDimension E (⋃₀ S) = sSup (intrinsicDimension E '' S)

def intrinsicDimensionDecompositionStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F),
    IsOMinimal E → ∀ {n : ℕ} (X : Set (Fin n → F)) (D : CylindricalDecomposition F n),
      IsDefinableDecomposition E D → Compatible D {X} →
      intrinsicDimension E X =
        sSup ((fun c : Cell F n => (c.dimension : WithBot ℕ)) ''
          {c ∈ D.1 | c.carrier ⊆ X})

def intrinsicDimensionFullIffInteriorStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F),
    IsOMinimal E → ∀ {n : ℕ} {X : Set (Fin n → F)}, Definable E X →
      letI := coordinateTopology F n
      intrinsicDimension E X = (n : WithBot ℕ) ↔ (interior X).Nonempty

def intrinsicDimensionZeroIffStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F),
    IsOMinimal E → ∀ {n : ℕ} {X : Set (Fin n → F)}, Definable E X →
      (intrinsicDimension E X = 0 ↔ X.Finite ∧ X.Nonempty)

def intrinsicDimensionBijectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F),
    ∀ {n m : ℕ} {X : Set (Fin n → F)} {Y : Set (Fin m → F)}
      (e : X ≃ Y), DefinableMap E (fun x => (e x).val) →
      intrinsicDimension E X = intrinsicDimension E Y

def intrinsicDimensionImageStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F),
    IsOMinimal E → ∀ {n m : ℕ} {X : Set (Fin n → F)} (f : X → Fin m → F),
      DefinableMap E f → intrinsicDimension E (range f) ≤ intrinsicDimension E X

end Specs.JointGeometry.GEO13_DimensionRules
