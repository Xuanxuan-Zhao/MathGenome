import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Realization
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Limits.Preserves.Over

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory Simplicial Topology

universe u v

namespace KTheoryFoundations.TopologyBisimplicialSpec

open TopologyModelSpec

/-- A bisimplicial set with the first (outer) degree fixed. -/
abbrev rows : BisimplicialSet.{u} ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  Functor.curry

/-- Interchange the two simplicial directions. -/
abbrev transpose : BisimplicialSet.{u} ⥤ BisimplicialSet.{u} :=
  (Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Prod.swap _ _)

/-- The ordinary topological product as a bifunctor on the product category. -/
def topologicalProduct : TopCat.{u} × TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (X.1 × X.2)
  map f := TopCat.ofHom ⟨fun x ↦ (f.1 x.1, f.2 x.2),
    (f.1.hom.continuous.comp continuous_fst).prodMk
      (f.2.hom.continuous.comp continuous_snd)⟩
  map_id _ := by ext x <;> rfl
  map_comp _ _ := by ext x <;> rfl

/-- Realization of a simplicial space by the coend of its levels times standard
topological simplices. The simplex factor is compact Hausdorff and locally compact,
so on compactly generated levels the displayed product has the required topology. -/
abbrev simplicialSpaceRealization : (SimplexCategoryᵒᵖ ⥤ TopCat.{u}) ⥤ TopCat.{u} where
    obj X := coend (Functor.curry.obj (X.prod SimplexCategory.toTop ⋙ topologicalProduct))
    map α := coend.map (Functor.curry.map
      (Functor.whiskerRight (NatTrans.prod α (𝟙 SimplexCategory.toTop)) topologicalProduct))
    map_id X := by
      apply coend.hom_ext
      intro n
      simp
      rfl
    map_comp α β := by
      apply coend.hom_ext
      intro n
      simp
      rfl

abbrev realizedRows : BisimplicialSet.{u} ⥤ SimplexCategoryᵒᵖ ⥤ TopCat.{u} :=
  rows ⋙ (Functor.whiskeringRight _ _ _).obj realization

/-- First realize each row, then realize the resulting simplicial space. -/
abbrev iteratedRealization : BisimplicialSet.{u} ⥤ TopCat.{u} :=
  realizedRows ⋙ simplicialSpaceRealization

/-- Insert a point of a row realization and a barycentric coordinate into the coend. -/
abbrev iteratedChart (X : BisimplicialSet.{u}) (n : SimplexCategory) :
    TopCat.of ((realizedRows.obj X).obj (op n) × SimplexCategory.toTop.{u}.obj n) ⟶
      iteratedRealization.obj X :=
  coend.ι (Functor.curry.obj
    ((realizedRows.obj X).prod SimplexCategory.toTop ⋙ topologicalProduct)) n

/-- The diagonal-to-iterated comparison is natural and uses the same coordinate in both
directions on a diagonal simplex. The transpose gives the other successive order. -/
def diagonalIteratedComparison : Prop :=
  ∃ e : bisimplicialRealization.{u} ≅ iteratedRealization.{u},
    ∀ (X : BisimplicialSet.{u}) (n : SimplexCategory)
      (x : X.obj (op n, op n)) (t : SimplexCategory.toTop.{u}.obj n),
      e.hom.app X (simplexMap (X := bisimplicialDiagonal.obj X) x t) =
        iteratedChart X n (simplexMap (X := (rows.obj X).obj (op n)) x t, t)

/-- The comparison for the order with the first direction realized first. -/
def diagonalTransposedComparison : Prop :=
  ∃ e : bisimplicialRealization.{u} ≅ transpose.{u} ⋙ iteratedRealization.{u},
    ∀ (X : BisimplicialSet.{u}) (n : SimplexCategory)
      (x : X.obj (op n, op n)) (t : SimplexCategory.toTop.{u}.obj n),
      e.hom.app X (simplexMap (X := bisimplicialDiagonal.obj X) x t) =
        iteratedChart (transpose.obj X) n
          (simplexMap (X := (rows.obj (transpose.obj X)).obj (op n)) x t, t)

/-- Degreewise weak equivalences in either direction induce a weak equivalence of
diagonal realizations. -/
def bisimplicialWeakEquivalence : Prop :=
  ∀ {X Y : BisimplicialSet.{u}} (f : X ⟶ Y),
    ((∀ n, IsWeakEquivalence ((realizedRows.map f).app n).hom) ∨
      (∀ n, IsWeakEquivalence ((realizedRows.map (transpose.map f)).app n).hom)) →
    IsWeakEquivalence (bisimplicialRealization.map f).hom

/-- A realized simplicial monomorphism has the homotopy extension property. -/
def realizationMonoHomotopyExtension : Prop :=
  ∀ {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (T : TopCat.{v})
    (f : C(realization.obj B, T)) (g : C(realization.obj A, T))
    (H : (f.comp (realization.map i).hom).Homotopy g),
    ∃ F : C(realization.obj B, T), ∃ K : f.Homotopy F,
      ∀ t a, K (t, realization.map i a) = H (t, a)

/-- Gluing for a natural map of spans along a monomorphism in each span. -/
def realizationPushoutGluing : Prop :=
  ∀ {F G : WalkingSpan ⥤ SSet.{u}} (f : F ⟶ G)
    [Mono (F.map WalkingSpan.Hom.fst)] [Mono (G.map WalkingSpan.Hom.fst)],
    (∀ j, IsWeakEquivalence (realization.map (f.app j)).hom) →
    IsWeakEquivalence (realization.map (colim.map f)).hom

/-- The actual map on inverse images over a simplex of a common base. -/
abbrev simplexPullbackMap {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} (f : X ⟶ Y)
    (h : f ≫ q = p) {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ S) :
    pullback p σ ⟶ pullback q σ :=
  pullback.map p σ q σ f (𝟙 _) (𝟙 _) (by simpa using h.symm) (by simp)

/-- If a map over a simplicial base is a weak equivalence over every base simplex,
it is a weak equivalence on the total realizations. -/
def simplexwiseWeakEquivalence : Prop :=
  ∀ {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} (f : X ⟶ Y) (h : f ≫ q = p),
    (∀ (n : ℕ) (σ : (Δ[n] : SSet.{u}) ⟶ S),
      IsWeakEquivalence (realization.map (simplexPullbackMap f h σ)).hom) →
    IsWeakEquivalence (realization.map f).hom

end KTheoryFoundations.TopologyBisimplicialSpec
