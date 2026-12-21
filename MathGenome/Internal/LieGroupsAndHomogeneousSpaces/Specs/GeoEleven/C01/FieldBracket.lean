import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Fields

open Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.FieldBracket

open Specs.GeoEleven.Fields

/-- Bracketing local smooth sections gives a smooth section on their common open domain. -/
def smoothFieldOn_bracketType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [FiniteDimensional ℝ E],
  ∀ {s : Set M}, IsOpen s →
    ∀ {X Y : (x : M) → TangentSpace 𝓘(ℝ, E) x},
      SmoothFieldOnValue 𝓘(ℝ, E) X s → SmoothFieldOnValue 𝓘(ℝ, E) Y s →
      SmoothFieldOnValue 𝓘(ℝ, E) (fieldBracketWithinValue 𝓘(ℝ, E) X Y s) s

/-- The bracket evaluated in an extended chart centered at the point. -/
def fieldBracketWithin_chartType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
  ∀ {s : Set M}, IsOpen s → ∀ {x : M}, x ∈ s →
    ∀ (X Y : (y : M) → TangentSpace 𝓘(ℝ, E) y),
      let c := extChartAt 𝓘(ℝ, E) x
      let Xc : E → E := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm X
      let Yc : E → E := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm Y
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x (fieldBracketWithinValue 𝓘(ℝ, E) X Y s x) =
        fderiv ℝ Yc (c x) (Xc (c x)) - fderiv ℝ Xc (c x) (Yc (c x))

/-- The same coordinate expression holds throughout any fixed extended chart. -/
def fieldBracketWithin_in_chartType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [FiniteDimensional ℝ E],
  ∀ {s : Set M}, IsOpen s → ∀ {X Y : (x : M) → TangentSpace 𝓘(ℝ, E) x},
    SmoothFieldOnValue 𝓘(ℝ, E) X s → SmoothFieldOnValue 𝓘(ℝ, E) Y s →
    ∀ {p x : M}, x ∈ s → x ∈ (extChartAt 𝓘(ℝ, E) p).source →
      let c := extChartAt 𝓘(ℝ, E) p
      let Xc : E → E := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm X
      let Yc : E → E := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm Y
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x (fieldBracketWithinValue 𝓘(ℝ, E) X Y s x) =
        fderiv ℝ Yc (c x) (Xc (c x)) - fderiv ℝ Xc (c x) (Yc (c x))

/-- The bracket reverses sign when the fields are exchanged. -/
def fieldBracketWithin_swapType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M],
  ∀ (X Y : (x : M) → TangentSpace 𝓘(ℝ, E) x) (s : Set M), fieldBracketWithinValue 𝓘(ℝ, E) X Y s =
      -fieldBracketWithinValue 𝓘(ℝ, E) Y X s

/-- The bracket is alternating. -/
def fieldBracketWithin_selfType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M],
  ∀ (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (s : Set M), fieldBracketWithinValue 𝓘(ℝ, E) X X s = 0

/-- Additivity in the first argument. -/
def fieldBracketWithin_add_leftType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [FiniteDimensional ℝ E],
  ∀ {s : Set M}, IsOpen s →
    ∀ {X Y : (x : M) → TangentSpace 𝓘(ℝ, E) x},
      SmoothFieldOnValue 𝓘(ℝ, E) X s → SmoothFieldOnValue 𝓘(ℝ, E) Y s →
      ∀ (Z : (x : M) → TangentSpace 𝓘(ℝ, E) x), ∀ x ∈ s,
        fieldBracketWithinValue 𝓘(ℝ, E) (X + Y) Z s x =
          fieldBracketWithinValue 𝓘(ℝ, E) X Z s x +
          fieldBracketWithinValue 𝓘(ℝ, E) Y Z s x

/-- Additivity in the second argument. -/
def fieldBracketWithin_add_rightType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [FiniteDimensional ℝ E],
  ∀ {s : Set M}, IsOpen s →
    ∀ {Y Z : (x : M) → TangentSpace 𝓘(ℝ, E) x},
      SmoothFieldOnValue 𝓘(ℝ, E) Y s → SmoothFieldOnValue 𝓘(ℝ, E) Z s →
      ∀ (X : (x : M) → TangentSpace 𝓘(ℝ, E) x), ∀ x ∈ s,
        fieldBracketWithinValue 𝓘(ℝ, E) X (Y + Z) s x =
          fieldBracketWithinValue 𝓘(ℝ, E) X Y s x +
          fieldBracketWithinValue 𝓘(ℝ, E) X Z s x

/-- Real homogeneity in the first argument. -/
def fieldBracketWithin_const_smul_leftType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [FiniteDimensional ℝ E],
  ∀ {s : Set M}, IsOpen s →
    ∀ {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}, SmoothFieldOnValue 𝓘(ℝ, E) X s →
      ∀ (a : ℝ) (Y : (x : M) → TangentSpace 𝓘(ℝ, E) x), ∀ x ∈ s,
        fieldBracketWithinValue 𝓘(ℝ, E) (a • X) Y s x = a • fieldBracketWithinValue 𝓘(ℝ, E) X Y s x

/-- Real homogeneity in the second argument. -/
def fieldBracketWithin_const_smul_rightType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [FiniteDimensional ℝ E],
  ∀ {s : Set M}, IsOpen s →
    ∀ {Y : (x : M) → TangentSpace 𝓘(ℝ, E) x}, SmoothFieldOnValue 𝓘(ℝ, E) Y s →
      ∀ (a : ℝ) (X : (x : M) → TangentSpace 𝓘(ℝ, E) x), ∀ x ∈ s,
        fieldBracketWithinValue 𝓘(ℝ, E) X (a • Y) s x = a • fieldBracketWithinValue 𝓘(ℝ, E) X Y s x

/-- The Jacobi identity in its derivation form. -/
def fieldBracketWithin_jacobiType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [FiniteDimensional ℝ E],
  ∀ {s : Set M}, IsOpen s →
    ∀ {X Y Z : (x : M) → TangentSpace 𝓘(ℝ, E) x},
      SmoothFieldOnValue 𝓘(ℝ, E) X s → SmoothFieldOnValue 𝓘(ℝ, E) Y s →
      SmoothFieldOnValue 𝓘(ℝ, E) Z s → ∀ x ∈ s,
        fieldBracketWithinValue 𝓘(ℝ, E) X (fieldBracketWithinValue 𝓘(ℝ, E) Y Z s) s x =
          fieldBracketWithinValue 𝓘(ℝ, E) (fieldBracketWithinValue 𝓘(ℝ, E) X Y s) Z s x +
          fieldBracketWithinValue 𝓘(ℝ, E) Y (fieldBracketWithinValue 𝓘(ℝ, E) X Z s) s x

/-- Multiplication by a smooth scalar function satisfies the bracket product rule. -/
def fieldBracketWithin_smul_rightType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [FiniteDimensional ℝ E],
  ∀ {s : Set M}, IsOpen s →
    ∀ {a : M → ℝ}, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ a s →
      ∀ {Y : (x : M) → TangentSpace 𝓘(ℝ, E) x}, SmoothFieldOnValue 𝓘(ℝ, E) Y s →
        ∀ (X : (x : M) → TangentSpace 𝓘(ℝ, E) x), ∀ x ∈ s,
          fieldBracketWithinValue 𝓘(ℝ, E) X (a • Y) s x =
            (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) a x (X x)) • Y x +
              a x • fieldBracketWithinValue 𝓘(ℝ, E) X Y s x

/-- A smooth map between open domains preserves related brackets on those domains. -/
def fieldsRelatedOn_bracketType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F],
  ∀ {s : Set M} {t : Set N}, IsOpen s → IsOpen t →
    ∀ {f : M → N}, MapsTo f s t → ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f s →
      ∀ {X Y : (x : M) → TangentSpace 𝓘(ℝ, E) x} {U V : (y : N) → TangentSpace 𝓘(ℝ, F) y},
        SmoothFieldOnValue 𝓘(ℝ, E) X s → SmoothFieldOnValue 𝓘(ℝ, E) Y s →
        SmoothFieldOnValue 𝓘(ℝ, F) U t → SmoothFieldOnValue 𝓘(ℝ, F) V t →
        (∀ x ∈ s, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x (X x) = U (f x)) →
        (∀ x ∈ s, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x (Y x) = V (f x)) →
        ∀ x ∈ s, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x (fieldBracketWithinValue 𝓘(ℝ, E) X Y s x) = fieldBracketWithinValue 𝓘(ℝ, F) U V t (f x)

/-- Brackets are related under any smooth map relating the two pairs of fields. -/
def fieldsRelated_bracketType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F],
  ∀ {f : M → N}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f →
    ∀ {X Y : (x : M) → TangentSpace 𝓘(ℝ, E) x} {U V : (y : N) → TangentSpace 𝓘(ℝ, F) y},
      SmoothFieldValue 𝓘(ℝ, E) X → SmoothFieldValue 𝓘(ℝ, E) Y →
      SmoothFieldValue 𝓘(ℝ, F) U → SmoothFieldValue 𝓘(ℝ, F) V →
      FieldsRelatedValue 𝓘(ℝ, E) 𝓘(ℝ, F) f X U → FieldsRelatedValue 𝓘(ℝ, E) 𝓘(ℝ, F) f Y V →
      FieldsRelatedValue 𝓘(ℝ, E) 𝓘(ℝ, F) f (fieldBracketValue 𝓘(ℝ, E) X Y) (fieldBracketValue 𝓘(ℝ, F) U V)

end Specs.GeoEleven.FieldBracket
