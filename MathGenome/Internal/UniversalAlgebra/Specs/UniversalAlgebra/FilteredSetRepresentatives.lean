import Mathlib.CategoryTheory.Limits.Types.Filtered

open CategoryTheory CategoryTheory.Limits

namespace Specs.UniversalAlgebra.FilteredSetRepresentatives

universe u v w a b

/-- Each element of a filtered colimit of sets comes from a stage. -/
def RepresentativeExists : Prop :=
  ∀ {J : Type v} [Category.{w} J] [IsFiltered J]
    {D : J ⥤ Type u} {c : Cocone D}, IsColimit c →
    ∀ x : c.pt, ∃ (j : J) (y : D.obj j), c.ι.app j y = x

/-- Colimit equality is agreement at a common stage. -/
def RepresentativeEqIff : Prop :=
  ∀ {J : Type v} [Category.{w} J] [IsFiltered J]
    {D : J ⥤ Type u} {c : Cocone D}, IsColimit c →
    ∀ {i j : J} (x : D.obj i) (y : D.obj j),
      c.ι.app i x = c.ι.app j y ↔
        ∃ (k : J) (f : i ⟶ k) (g : j ⟶ k), D.map f x = D.map g y

/-- Representatives from the same stage can be compared using one arrow. -/
def SameStageEqIff : Prop :=
  ∀ {J : Type v} [Category.{w} J] [IsFiltered J]
    {D : J ⥤ Type u} {c : Cocone D}, IsColimit c →
    ∀ {i : J} (x y : D.obj i), c.ι.app i x = c.ι.app i y ↔
      ∃ (k : J) (f : i ⟶ k), D.map f x = D.map f y

/-- One stage realizes the finite family of specified equalities. Each source object has
one arrow to that stage, shared by all representatives at the source object. -/
def SimultaneousRepresentatives : Prop :=
  ∀ {J : Type v} [Category.{w} J] [IsFiltered J]
    {D : J ⥤ Type u} {c : Cocone D}, IsColimit c →
    ∀ {A : Type a} {E : Type b} [Finite A] [Finite E]
      (stage : A → J) (x : ∀ i, D.obj (stage i)) (left right : E → A),
      (∀ e, c.ι.app (stage (left e)) (x (left e)) =
        c.ι.app (stage (right e)) (x (right e))) →
      ∃ (k : J) (arrow : ∀ j ∈ Set.range stage, j ⟶ k),
        ∀ e, D.map (arrow _ (Set.mem_range_self (left e))) (x (left e)) =
          D.map (arrow _ (Set.mem_range_self (right e))) (x (right e))

/-- Every finite tuple lifts to one stage, including the empty tuple. -/
def TupleLift : Prop :=
  ∀ {J : Type v} [Category.{w} J] [IsFiltered J]
    {D : J ⥤ Type u} {c : Cocone D}, IsColimit c →
    ∀ {A : Type a} [Finite A] (x : A → c.pt),
      ∃ (j : J) (y : A → D.obj j), ∀ i, c.ι.app j (y i) = x i

/-- Two finite tuple lifts have the same colimit image exactly when one pair of
transition arrows makes their images agree coordinatewise. -/
def TupleLiftEqIff : Prop :=
  ∀ {J : Type v} [Category.{w} J] [IsFiltered J]
    {D : J ⥤ Type u} {c : Cocone D}, IsColimit c →
    ∀ {A : Type a} [Finite A] {i j : J} (x : A → D.obj i) (y : A → D.obj j),
      (∀ p, c.ι.app i (x p) = c.ι.app j (y p)) ↔
        ∃ (k : J) (f : i ⟶ k) (g : j ⟶ k), ∀ p, D.map f (x p) = D.map g (y p)

end Specs.UniversalAlgebra.FilteredSetRepresentatives
