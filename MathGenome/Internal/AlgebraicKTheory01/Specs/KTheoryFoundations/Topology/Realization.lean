import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-! Realization of simplicial cell attachments, products, and classifying-space maps. -/

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory
open scoped Simplicial Topology

universe u v

namespace KTheoryFoundations.TopologyRealizationSpec

open TopologyModelSpec

open SSet.relativeCellComplexOfMono in
/-- A relative skeleton is attached by one simplex for each new nondegenerate simplex. -/
def realizedSkeletonPushout : Prop :=
  ∀ {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] (n : ℕ),
    IsPushout (realization.map (t i n)) (realization.map (l i n))
      (realization.map (r i n)) (realization.map (b i n))

/-- The CW structure on the actual realization, with its given topology and simplex charts. -/
def realizationCW : Prop :=
  ∀ X : SSet.{u}, ∃ c : P202.Cellular.CWStructure (realization.obj X),
    (∀ n : ℕ, ∃ e : c.Cell n ≃ X.nonDegenerate n,
      ∀ a : c.Cell n,
        ∃ h : P202.Cellular.Disk n ≃ₜ SimplexCategory.toTop.{u}.obj ⦋n⦌,
          ∀ t, c.characteristic n a t = simplexMap (e a).val (h t)) ∧
    (∀ n : ℕ, Set.range (realization.map (X.skeleton n).ι) =
      @P202.Cellular.skeletonLT (realization.obj X) _ c.toCellStructure n)

/-- The canonical product comparison, with both realized projections. -/
def realizationProduct : Prop :=
  ∀ X Y : SSet.{u},
    ∃ e : realization.obj (X ⊗ Y) ≅
        compactlyGeneratedProduct (realization.obj X) (realization.obj Y),
      ∀ z, e.hom z = (realization.map (fst X Y) z, realization.map (snd X Y) z)

/-- The actual map between realizations has a homotopy inverse if it is a weak equivalence. -/
def realizationWhitehead : Prop :=
  ∀ {X : SSet.{u}} {Y : SSet.{v}} (f : C(realization.obj X, realization.obj Y)),
    IsWeakEquivalence f → P202Specs.Topology.HasHomotopyInverse f

/-- Realization of a simplicial cylinder gives a topological homotopy. -/
def simplicialCylinderHomotopy : Prop :=
  ∀ {X Y : SSet.{u}} {f g : X ⟶ Y} (h : X ⊗ Δ[1] ⟶ Y),
    SSet.ι₀ ≫ h = f → SSet.ι₁ ≫ h = g →
    (realization.map f).hom.Homotopic (realization.map g).hom

/-- Natural transformations induce homotopies between the realized maps. -/
def classifyingNatTrans : Prop :=
  ∀ {D E : Type u} [Category.{v} D] [Category.{v} E] {F G : D ⥤ E}, (F ⟶ G) →
    (classifyingSpace.map F.toCatHom).hom.Homotopic (classifyingSpace.map G.toCatHom).hom

/-- An equivalence of categories induces a homotopy equivalence on classifying spaces. -/
def classifyingEquivalence : Prop :=
  ∀ {D E : Type u} [Category.{v} D] [Category.{v} E] (e : D ≌ E),
    P202Specs.Topology.HasHomotopyInverse (classifyingSpace.map e.functor.toCatHom).hom

/-- An initial object contracts the classifying space to its vertex. -/
def classifyingInitialContraction : Prop :=
  ∀ {D : Type u} [Category.{v} D] {d : D}, IsInitial d →
    (ContinuousMap.id (classifyingSpace.obj (Cat.of D))).Homotopic
      (ContinuousMap.const _ (classifyingVertex d))

/-- A terminal object contracts the classifying space to its vertex. -/
def classifyingTerminalContraction : Prop :=
  ∀ {D : Type u} [Category.{v} D] {d : D}, IsTerminal d →
    (ContinuousMap.id (classifyingSpace.obj (Cat.of D))).Homotopic
      (ContinuousMap.const _ (classifyingVertex d))

end KTheoryFoundations.TopologyRealizationSpec
