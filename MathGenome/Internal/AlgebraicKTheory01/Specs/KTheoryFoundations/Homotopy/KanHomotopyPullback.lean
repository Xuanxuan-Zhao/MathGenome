import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Realization
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-! The canonical comparison for a Kan pullback and the singular realization counit. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open scoped Simplicial Topology unitInterval
open SSet.modelCategoryQuillen

universe u v w

namespace KTheoryFoundations.KanHomotopyPullbackSpec

open TopologyModelSpec

/-- Triples consisting of points of the two legs and a path from the image of the
first point to the image of the second. Use the subspace topology from the
product with the compact-open path space, as for the common homotopy fiber. -/
def PathHomotopyPullback {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Z)) (g : C(Y, Z)) :=
  {p : (X × Y) × C(I, Z) // p.2 0 = f p.1.1 ∧ p.2 1 = g p.1.2}

instance {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Z)) (g : C(Y, Z)) : TopologicalSpace (PathHomotopyPullback f g) :=
  inferInstanceAs (TopologicalSpace
    {p : (X × Y) × C(I, Z) // p.2 0 = f p.1.1 ∧ p.2 1 = g p.1.2})

/-- The realized projections together with the constant path given by the
strict pullback identity. -/
def kanPullbackComparison {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    C(realization.obj (pullback f g),
      PathHomotopyPullback (realization.map f).hom (realization.map g).hom) := by
  let a := (realization.map (pullback.fst f g)).hom
  let b := (realization.map (pullback.snd f g)).hom
  let F := (realization.map f).hom
  have comm (p : realization.obj (pullback f g)) : F (a p) = realization.map g (b p) := by
    have h := congrArg (fun k => realization.map k)
      (pullback.condition (f := f) (g := g))
    rw [Functor.map_comp, Functor.map_comp] at h
    exact CategoryTheory.congr_fun h p
  exact ⟨fun p => ⟨((a p, b p), ContinuousMap.const I (F (a p))), rfl, comm p⟩,
    (a.continuous.prodMk b.continuous |>.prodMk
      ((ContinuousMap.continuous_const').comp (F.continuous.comp a.continuous))).subtype_mk _⟩

def kanPullbackComparisonType := type_of% (@kanPullbackComparison)

/-- The constant-path comparison is a weak homotopy equivalence for a cospan
of Kan complexes whose right leg is a Kan fibration. -/
def kanPullbackWeakEquivalence : Prop :=
  ∀ {X Y Z : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]
    (f : X ⟶ Z) (g : Y ⟶ Z) [Fibration g],
    IsWeakEquivalence (kanPullbackComparison f g)

/-- Evaluation from the realization of the singular simplicial set, given by
the counit of the actual realization–singular adjunction. -/
def singularRealizationWeakEquivalence : Prop :=
  ∀ Y : TopCat.{u}, IsWeakEquivalence (sSetTopAdj.counit.app Y).hom

end KTheoryFoundations.KanHomotopyPullbackSpec
