import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowIntersectionRing
import Mathlib.AlgebraicGeometry.PullbackCarrier

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped BigOperators

universe u

namespace Specs.SchemeFoundations.GraphCycleOnClopenBlocks

open Specs.SchemeFoundations.ChowIntersectionRing (ComponentPresentation)
open _root_.SchemeFoundations.ChowCycleSpecs (closedCycle properPush)

/-- The actual product of the component inclusions over the identity of the base is open. -/
def productBlockIsOpenType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}} {p : X ⟶ Spec (.of k)}
    {q : Y ⟶ Spec (.of k)} {ι κ : Type u}
    (EX : ComponentPresentation p ι) (EY : ComponentPresentation q κ) (i : ι) (v : κ),
    IsOpenImmersion (pullback.map _ _ p q (EX.inclusion i) (EY.inclusion v) (𝟙 _)
      (Category.comp_id _) (Category.comp_id _))

/-- The actual product of the component inclusions over the identity of the base is closed. -/
def productBlockIsClosedType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}} {p : X ⟶ Spec (.of k)}
    {q : Y ⟶ Spec (.of k)} {ι κ : Type u}
    (EX : ComponentPresentation p ι) (EY : ComponentPresentation q κ) (i : ι) (v : κ),
    IsClosedImmersion (pullback.map _ _ p q (EX.inclusion i) (EY.inclusion v) (𝟙 _)
      (Category.comp_id _) (Category.comp_id _))

def productBlocksDisjointType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}} {p : X ⟶ Spec (.of k)}
    {q : Y ⟶ Spec (.of k)} {ι κ : Type u}
    (EX : ComponentPresentation p ι) (EY : ComponentPresentation q κ),
    Pairwise fun a b : ι × κ =>
      Disjoint
        (Set.range (pullback.map _ _ p q (EX.inclusion a.1) (EY.inclusion a.2) (𝟙 _)
          (Category.comp_id _) (Category.comp_id _)))
        (Set.range (pullback.map _ _ p q (EX.inclusion b.1) (EY.inclusion b.2) (𝟙 _)
          (Category.comp_id _) (Category.comp_id _)))

def productBlocksCoverType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}} {p : X ⟶ Spec (.of k)}
    {q : Y ⟶ Spec (.of k)} {ι κ : Type u}
    (EX : ComponentPresentation p ι) (EY : ComponentPresentation q κ),
    (⋃ a : ι × κ,
      Set.range (pullback.map _ _ p q (EX.inclusion a.1) (EY.inclusion a.2) (𝟙 _)
        (Category.comp_id _) (Category.comp_id _))) = Set.univ

/-- The cycle of the closed immersion is the sum of the closed component cycles pushed
into the ambient scheme. The integer dimension is unrestricted. -/
noncomputable def closedCycleDecompositionType : Prop :=
  ∀ {k : Type u} [Field k] {X W : Scheme.{u}} {p : X ⟶ Spec (.of k)}
    {ι κ : Type u} [Finite ι] [IsNoetherian W]
    (E : ComponentPresentation p ι) (j : X ⟶ W) [IsClosedImmersion j]
    {block : κ → Scheme.{u}} [∀ v, IsNoetherian (block v)]
    (b : ∀ v, block v ⟶ W) [∀ v, IsOpenImmersion (b v)] [∀ v, IsClosedImmersion (b v)],
    (Pairwise fun v w => Disjoint (Set.range (b v)) (Set.range (b w))) →
    ∀ (t : ι → κ) (jPart : ∀ i, E.scheme i ⟶ block (t i)) [∀ i, IsClosedImmersion (jPart i)],
      (∀ i, jPart i ≫ b (t i) = E.inclusion i ≫ j) →
      ∀ r : ℤ, letI := Fintype.ofFinite ι
        closedCycle r j = ∑ i, properPush (b (t i)) r (closedCycle r (jPart i))

end Specs.SchemeFoundations.GraphCycleOnClopenBlocks
