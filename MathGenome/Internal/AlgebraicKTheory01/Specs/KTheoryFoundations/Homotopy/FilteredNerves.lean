import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.CategoryTheory.Filtered.Basic

/-! Filtered simplicial and categorical diagrams and their realized homotopy invariants. -/

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial Topology

universe u v

namespace KTheoryFoundations.FilteredNervesSpec

open TopologyModelSpec

noncomputable section

variable {J : Type u} [SmallCategory J]

/-- Compact-source continuous maps, with their actual postcomposition maps. -/
def continuousMaps (T : Type v) [TopologicalSpace T] : TopCat.{u} ⥤ Type (max u v) where
  obj X := C(T, X)
  map f := ↾fun g ↦ f.hom.comp g
  map_id _ := by ext g t; rfl
  map_comp _ _ := by ext g t; rfl

/-- Path components, with their actual induced maps. -/
def components : TopCat.{u} ⥤ Type u where
  obj X := PiZero X
  map f := ↾(piZeroMap f.hom)
  map_id _ := by
    ext a
    exact Quotient.inductionOn a fun _ ↦ rfl
  map_comp _ _ := by
    ext a
    exact Quotient.inductionOn a fun _ ↦ rfl

/-- The point at a later stage of a diagram, indexed by an arrow from the starting stage. -/
def laterPoint (F : J ⥤ SSet.{u}) {i : J} (x : realization.obj (F.obj i))
    (j : Under i) : realization.obj (F.obj j.right) :=
  realization.map (F.map j.hom) x

/-- The pointed realized transition, with basepoint given by the indexing arrow. -/
def laterMap (F : J ⥤ SSet.{u}) {i : J} (x : realization.obj (F.obj i))
    {j k : Under i} (f : j ⟶ k) : BasedMap (laterPoint F x j) (laterPoint F x k) :=
  ⟨(realization.map (F.map f.right)).hom, by
    dsimp only [laterPoint]
    rw [← TopCat.comp_app, ← Functor.map_comp, ← Functor.map_comp, Under.w]⟩

/-- The diagram of positive homotopy groups over the undercategory of the starting stage. -/
def laterGroups (F : J ⥤ SSet.{u}) {i : J} (x : realization.obj (F.obj i))
    (n : ℕ) : Under i ⥤ GrpCat.{u} where
  obj j := GrpCat.of (PiSucc n (laterPoint F x j))
  map f := GrpCat.ofHom (piSuccMap n (laterMap F x f))
  map_id j := by
    ext a
    refine Quotient.inductionOn a fun g ↦ ?_
    change Quotient.mk _ (P202Specs.Topology.cubeMap (laterMap F x (𝟙 j)) g) =
      Quotient.mk _ g
    congr 1
    ext t
    change realization.map (F.map (𝟙 j.right)) (g t) = g t
    simp
  map_comp {j k l} f g := by
    ext a
    refine Quotient.inductionOn a fun p ↦ ?_
    change Quotient.mk _ (P202Specs.Topology.cubeMap (laterMap F x (f ≫ g)) p) =
      Quotient.mk _ (P202Specs.Topology.cubeMap (laterMap F x g)
        (P202Specs.Topology.cubeMap (laterMap F x f) p))
    congr 1
    ext t
    change realization.map (F.map (f.right ≫ g.right)) (p t) =
      realization.map (F.map g.right) (realization.map (F.map f.right) (p t))
    simp

/-- The pointed map to the cocone vertex. -/
def pointedLeg {F : J ⥤ SSet.{u}} (c : Cocone F) {i : J}
    (x : realization.obj (F.obj i)) (j : Under i) :
    BasedMap (laterPoint F x j) (realization.map (c.ι.app i) x) :=
  ⟨(realization.map (c.ι.app j.right)).hom, by
    dsimp only [laterPoint]
    rw [← TopCat.comp_app, ← Functor.map_comp, c.w]⟩

/-- The canonical cocone of homotopy groups at the images of a fixed basepoint. -/
def groupCocone {F : J ⥤ SSet.{u}} (c : Cocone F) {i : J}
    (x : realization.obj (F.obj i)) (n : ℕ) : Cocone (laterGroups F x n) where
  pt := GrpCat.of (PiSucc n (realization.map (c.ι.app i) x))
  ι.app j := GrpCat.ofHom (piSuccMap n (pointedLeg c x j))
  ι.naturality j k f := by
    ext a
    refine Quotient.inductionOn a fun p ↦ ?_
    change Quotient.mk _ (P202Specs.Topology.cubeMap (pointedLeg c x k)
        (P202Specs.Topology.cubeMap (laterMap F x f) p)) =
      Quotient.mk _ (P202Specs.Topology.cubeMap (pointedLeg c x j) p)
    congr 1
    ext t
    change realization.map (c.ι.app k.right) (realization.map (F.map f.right) (p t)) =
      realization.map (c.ι.app j.right) (p t)
    rw [← TopCat.comp_app, ← Functor.map_comp, c.w]

/-- Finite simplicial sets, including finite subcomplexes of the vertex, factor through
a stage. Equality of maps out of a finite simplicial set is detected at a stage. -/
def finiteSimplicialData : Prop :=
  ∀ {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ SSet.{u}}
    {c : Cocone F}, IsColimit c → ∀ (A : SSet.{u}) [A.Finite],
      Nonempty (IsColimit ((coyoneda.obj (op A)).mapCocone c))

/-- A compact map into a realization factors through a finite simplicial subcomplex. -/
def compactSimplicialSupport : Prop :=
  ∀ (X : SSet.{u}) {T : Type v} [TopologicalSpace T] [CompactSpace T]
    (f : C(T, realization.obj X)), ∃ (A : X.Subcomplex), SSet.Finite (A : SSet) ∧
      ∃ g : C(T, realization.obj (A : SSet)), (realization.map A.ι).hom.comp g = f

/-- Compact-source maps into the realization lift to stages and have their
equalities detected at stages. This applies to disks and compact homotopy domains. -/
def compactMapsColimit : Prop :=
  ∀ {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ SSet.{u}}
    {c : Cocone F}, IsColimit c → ∀ (T : Type v) [TopologicalSpace T] [CompactSpace T],
      Nonempty (IsColimit ((realization ⋙ continuousMaps T).mapCocone c))

/-- The actual component maps exhibit the components of the realization as a colimit. -/
def componentColimit : Prop :=
  ∀ {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ SSet.{u}}
    {c : Cocone F}, IsColimit c →
      Nonempty (IsColimit ((realization ⋙ components).mapCocone c))

/-- The canonical homomorphisms exhibit the target groups as filtered colimits at the
images of any stage point, in particular at the image of each stage vertex. -/
def homotopyGroupColimit : Prop :=
  ∀ {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ SSet.{u}}
    {c : Cocone F}, IsColimit c → ∀ (i : J) (x : realization.obj (F.obj i)) (n : ℕ),
      Nonempty (IsColimit (groupCocone c x n))

/-- The nerve commutes with filtered colimits of small categories, degreewise. -/
def nerveColimit : Prop :=
  ∀ {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ Cat.{u,u}}
    {c : Cocone F}, IsColimit c → Nonempty (IsColimit (nerveFunctor.mapCocone c))

/-- If all transitions are weak equivalences, so are the maps to the realized colimit. -/
def realizedStagesWeak : Prop :=
  ∀ {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ SSet.{u}}
    {c : Cocone F}, IsColimit c →
    (∀ {i j : J} (f : i ⟶ j), IsWeakEquivalence (realization.map (F.map f)).hom) →
    ∀ i : J, IsWeakEquivalence (realization.map (c.ι.app i)).hom

/-- Every stage maps by a weak equivalence to the classifying space of the
filtered categorical colimit when the transition functors induce weak equivalences. -/
def classifyingStagesWeak : Prop :=
  ∀ {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ Cat.{u,u}}
    {c : Cocone F}, IsColimit c →
    (∀ {i j : J} (f : i ⟶ j), IsWeakEquivalence (classifyingSpace.map (F.map f)).hom) →
    ∀ i : J, IsWeakEquivalence (classifyingSpace.map (c.ι.app i)).hom

/-- For a filtered union along embeddings of categories, it suffices that every
finite composable string in the union already occurs at a stage. -/
def classifyingUnionWeak : Prop :=
  ∀ {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ Cat.{u,u}}
    (c : Cocone F),
    (∀ i : J, Mono (nerveFunctor.map (c.ι.app i))) →
    (∀ (n : SimplexCategoryᵒᵖ) (a : (nerveFunctor.obj c.pt).obj n),
      ∃ (i : J) (b : (nerveFunctor.obj (F.obj i)).obj n),
        (nerveFunctor.map (c.ι.app i)).app n b = a) →
    (∀ {i j : J} (f : i ⟶ j), IsWeakEquivalence (classifyingSpace.map (F.map f)).hom) →
    ∀ i : J, IsWeakEquivalence (classifyingSpace.map (c.ι.app i)).hom

end

end KTheoryFoundations.FilteredNervesSpec
