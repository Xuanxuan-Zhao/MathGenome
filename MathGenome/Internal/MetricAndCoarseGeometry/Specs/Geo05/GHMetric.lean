import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.GH

open Set Metric GromovHausdorff
open scoped ENNReal Topology

universe u v w

namespace Specs.Geo05

/-- The two directed suprema give the Hausdorff distance of nonempty compact sets. -/
def HausdorffDistFormula : Prop :=
  ∀ {Z : Type w} [MetricSpace Z] {A B : Set Z},
    IsCompact A → IsCompact B → A.Nonempty → B.Nonempty →
      hausdorffDist A B =
        max (sSup ((fun a => infDist a B) '' A)) (sSup ((fun b => infDist b A) '' B))

/-- Every ambient realization bounds the Gromov–Hausdorff distance from above. -/
def GHDistLowerBound : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {Y : Type v} [MetricSpace Y] [CompactSpace Y] [Nonempty Y],
    ∀ {Z : Type w} [MetricSpace Z] {f : X → Z} {g : Y → Z},
      Isometry f → Isometry g → ghDist X Y ≤ hausdorffDist (range f) (range g)

/-- The Gromov–Hausdorff distance is attained by isometric copies in bounded sequences. -/
def GHDistOptimalRealization : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {Y : Type v} [MetricSpace Y] [CompactSpace Y] [Nonempty Y],
    ∃ (f : X → lp (fun _ : ℕ => ℝ) ∞) (g : Y → lp (fun _ : ℕ => ℝ) ∞),
      Isometry f ∧ Isometry g ∧ ghDist X Y = hausdorffDist (range f) (range g)

/-- The infimum over all isometric realizations in the ambient universe. -/
def GHDistInfimum : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {Y : Type v} [MetricSpace Y] [CompactSpace Y] [Nonempty Y],
    ghDist X Y = sInf {r : ℝ | ∃ (Z : Type w) (_ : MetricSpace Z)
      (f : X → Z) (g : Y → Z), Isometry f ∧ Isometry g ∧ r = hausdorffDist (range f) (range g)}

/-- Compact metric spaces have distance zero exactly when they are isometric. -/
def GHDistZeroIff : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {Y : Type v} [MetricSpace Y] [CompactSpace Y] [Nonempty Y],
    ghDist X Y = 0 ↔ Nonempty (X ≃ᵢ Y)

/-- The metric distance of the isometry classes is the Gromov–Hausdorff distance. -/
def GHClassDistance : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {Y : Type v} [MetricSpace Y] [CompactSpace Y] [Nonempty Y],
    dist (toGHSpace X) (toGHSpace Y) = ghDist X Y

/-- Membership in the same isometry class amounts to a surjective isometry. -/
def GHClassEquality : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {Y : Type v} [MetricSpace Y] [CompactSpace Y] [Nonempty Y],
    toGHSpace X = toGHSpace Y ↔ Nonempty (X ≃ᵢ Y)

/-- The Gromov–Hausdorff triangle inequality. -/
def GHDistTriangle : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (Y : Type v) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (Z : Type w) [MetricSpace Z] [CompactSpace Z] [Nonempty Z],
      ghDist X Z ≤ ghDist X Y + ghDist Y Z

/-- Each class comes from its nonempty compact metric representative. -/
def GHClassRepresentative : Prop :=
  ∀ p : GHSpace, toGHSpace p.Rep = p

/-- The metric space of isometry classes of nonempty compact metric spaces is complete. -/
def GHClassComplete : Prop :=
  CompleteSpace GHSpace

/-- Every sequence Cauchy for the Gromov–Hausdorff distance has a nonempty compact limit. -/
def CompactGHCauchyLimit : Prop :=
  ∀ (X : ℕ → Type u) [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)],
    (∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ghDist (X m) (X n) < ε) →
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : Nonempty Y),
      CompactGHConverges X Y

end Specs.Geo05
