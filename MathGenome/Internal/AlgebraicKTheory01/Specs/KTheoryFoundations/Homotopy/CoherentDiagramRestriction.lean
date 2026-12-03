import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.HomotopyColimit
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.LiftingProperties.Limits

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u v w

namespace KTheoryFoundations.CoherentDiagramRestrictionSpec

open HomotopyColimitSpec TopologyModelSpec

/-- The map of path fibers in the transition square of a strict diagram map. -/
def transitionFiberMap {J : Type v} [Category.{w} J]
    {X Y : J ⥤ TopCat.{max u v w}} (α : X ⟶ Y) {i j : J} (f : i ⟶ j)
    (y : Y.obj i) :
    C(HomotopyFiber (α.app i).hom y, HomotopyFiber (α.app j).hom (Y.map f y)) :=
  fiberMap (X.map f).hom (Y.map f).hom
    (congrArg TopCat.Hom.hom (α.naturality f).symm) y

/-- A strict diagram map is cartesian if every transition square induces a
weak equivalence on homotopy fibers at every source point. -/
def HasCartesianTransitions {J : Type v} [Category.{w} J]
    {X Y : J ⥤ TopCat.{max u v w}} (α : X ⟶ Y) : Prop :=
  ∀ ⦃i j : J⦄ (f : i ⟶ j) (y : Y.obj i),
    IsWeakEquivalence (transitionFiberMap.{u,v,w} α f y)

/-- Restriction of a coherent diagram along a simplicial map. -/
def restrictCoherentDiagram {A S : SSet.{u}} (e : A ⟶ S)
    (X : CoherentSpaceDiagram S) : CoherentSpaceDiagram A where
  obj := Over.mk (pullback.snd X.obj.hom e)
  property n i hi := by
    change HasLiftingProperty (SSet.horn n i).ι (pullback.snd X.obj.hom e)
    have := X.property n i hi
    infer_instance

/-- Restriction of a map of coherent diagrams along the same simplicial map. -/
def restrictCoherentMap {A S : SSet.{u}} (e : A ⟶ S) {X Y : CoherentSpaceDiagram S}
    (α : X ⟶ Y) : restrictCoherentDiagram e X ⟶ restrictCoherentDiagram e Y :=
  ObjectProperty.homMk <| Over.homMk
    (pullback.map X.obj.hom e Y.obj.hom e α.hom.left (𝟙 _) (𝟙 _) (by simp) (by simp))
    (by simp [restrictCoherentDiagram])

/-- A transition square over an edge of the index is homotopy cartesian
when the fibers at its endpoints agree with the corresponding fibers
over the total diagram restricted to the edge. For a left fibration the
terminal endpoint inclusion over Δ[1] is a homotopy equivalence, so the
condition there also gives the usual interpretation in terms of transport. -/
def HasCoherentCartesianTransitions {S : SSet.{u}} {X Y : CoherentSpaceDiagram S}
    (α : X ⟶ Y) : Prop :=
  ∀ (e : (Δ[1] : SSet.{u}) ⟶ S) (t : (Δ[1] : SSet.{u}) _⦋0⦌)
    (y : groupoidCompletion.obj (coherentStage (restrictCoherentDiagram e Y) t)),
    IsWeakEquivalence (coherentHomotopyColimitFiberMap (restrictCoherentMap e α) t y)

section CoherentSimplexDiagrams

variable (S : SSet.{u})

/-- The diagram of representable simplices of a simplicial index. The arrow
from a simplex to a larger simplex is its actual representing simplex map. -/
def indexSimplexDiagram : S.Elementsᵒᵖ ⥤ SSet.{u} :=
  { obj := fun i ↦ i.unop.obj.unop
    map := fun a ↦ a.unop.hom.unop
    map_id := fun _ ↦ rfl
    map_comp := fun _ _ ↦ rfl } ⋙ SSet.stdSimplex

/-- The structure maps of the representable simplices into the index. -/
def indexSimplexAugmentation :
    indexSimplexDiagram S ⟶ (Functor.const S.Elementsᵒᵖ).obj S where
  app i := SSet.yonedaEquiv.symm i.unop.val
  naturality i j f := by
    change SSet.stdSimplex.map f.unop.hom.unop ≫ SSet.yonedaEquiv.symm j.unop.val =
      SSet.yonedaEquiv.symm i.unop.val ≫ 𝟙 S
    rw [Category.comp_id, SSet.yonedaEquiv_symm_naturality_left]
    exact congrArg SSet.yonedaEquiv.symm f.unop.map_val

/-- A strict diagram of restrictions of the category of elements of a
coherent diagram to all the representable simplices of its index. -/
def coherentSimplexDiagram (X : CoherentSpaceDiagram S) : S.Elementsᵒᵖ ⥤ SSet.{u} :=
  Over.lift (indexSimplexDiagram S) (indexSimplexAugmentation S) ⋙
    Over.pullback X.obj.hom ⋙ Over.forget X.obj.left

/-- Projection from each simplex restriction to the original simplicial
category of elements. -/
def coherentSimplexAugmentation (X : CoherentSpaceDiagram S) :
    coherentSimplexDiagram S X ⟶ (Functor.const S.Elementsᵒᵖ).obj X.obj.left where
  app i := pullback.snd ((indexSimplexAugmentation S).app i) X.obj.hom
  naturality i j f := by
    change (coherentSimplexDiagram S X).map f ≫
      pullback.snd ((indexSimplexAugmentation S).app j) X.obj.hom =
        pullback.snd ((indexSimplexAugmentation S).app i) X.obj.hom ≫ 𝟙 X.obj.left
    rw [Category.comp_id]
    exact Over.w ((Over.pullback X.obj.hom).map
      ((Over.lift (indexSimplexDiagram S) (indexSimplexAugmentation S)).map f))

set_option backward.isDefEq.respectTransparency false in
private def coherentSimplexComponent {X Y : CoherentSpaceDiagram S} (α : X ⟶ Y)
    (i : S.Elementsᵒᵖ) : (coherentSimplexDiagram S X).obj i ⟶ (coherentSimplexDiagram S Y).obj i :=
  pullback.lift (pullback.fst ((indexSimplexAugmentation S).app i) X.obj.hom)
    (pullback.snd ((indexSimplexAugmentation S).app i) X.obj.hom ≫ α.hom.left)
    (by
      change pullback.fst ((indexSimplexAugmentation S).app i) X.obj.hom ≫
        (indexSimplexAugmentation S).app i = (_ ≫ α.hom.left) ≫ Y.obj.hom
      rw [Category.assoc, Over.w α.hom]
      exact pullback.condition)

theorem coherentSimplexComponent_fst {X Y : CoherentSpaceDiagram S} (α : X ⟶ Y)
    (i : S.Elementsᵒᵖ) :
    coherentSimplexComponent S α i ≫ pullback.fst ((indexSimplexAugmentation S).app i) Y.obj.hom =
      pullback.fst ((indexSimplexAugmentation S).app i) X.obj.hom :=
  pullback.lift_fst _ _ _

theorem coherentSimplexComponent_snd {X Y : CoherentSpaceDiagram S} (α : X ⟶ Y)
    (i : S.Elementsᵒᵖ) :
    coherentSimplexComponent S α i ≫ pullback.snd ((indexSimplexAugmentation S).app i) Y.obj.hom =
      pullback.snd ((indexSimplexAugmentation S).app i) X.obj.hom ≫ α.hom.left :=
  pullback.lift_snd _ _ _

theorem coherentSimplexDiagram_map_fst (X : CoherentSpaceDiagram S)
    {i j : S.Elementsᵒᵖ} (f : i ⟶ j) :
    (coherentSimplexDiagram S X).map f ≫ pullback.fst ((indexSimplexAugmentation S).app j) X.obj.hom =
      pullback.fst ((indexSimplexAugmentation S).app i) X.obj.hom ≫ (indexSimplexDiagram S).map f :=
  pullback.lift_fst _ _ _

theorem coherentSimplexDiagram_map_snd (X : CoherentSpaceDiagram S)
    {i j : S.Elementsᵒᵖ} (f : i ⟶ j) :
    (coherentSimplexDiagram S X).map f ≫ pullback.snd ((indexSimplexAugmentation S).app j) X.obj.hom =
      pullback.snd ((indexSimplexAugmentation S).app i) X.obj.hom :=
  pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of a coherent transformation to all the simplices assembles
into the canonical map of strict diagrams. -/
def coherentSimplexMap {X Y : CoherentSpaceDiagram S} (α : X ⟶ Y) :
    coherentSimplexDiagram S X ⟶ coherentSimplexDiagram S Y where
  app := coherentSimplexComponent S α
  naturality i j f := by
    apply pullback.hom_ext
    · change ((_ ≫ coherentSimplexComponent S α j) ≫
          pullback.fst ((indexSimplexAugmentation S).app j) Y.obj.hom) =
        ((coherentSimplexComponent S α i ≫ _) ≫
          pullback.fst ((indexSimplexAugmentation S).app j) Y.obj.hom)
      simp only [Category.assoc, coherentSimplexComponent_fst, coherentSimplexDiagram_map_fst,
        (reassoc_of% coherentSimplexComponent_fst)]
    · change ((_ ≫ coherentSimplexComponent S α j) ≫
          pullback.snd ((indexSimplexAugmentation S).app j) Y.obj.hom) =
        ((coherentSimplexComponent S α i ≫ _) ≫
          pullback.snd ((indexSimplexAugmentation S).app j) Y.obj.hom)
      simp only [Category.assoc, coherentSimplexComponent_snd, coherentSimplexDiagram_map_snd,
        (reassoc_of% coherentSimplexDiagram_map_snd)]

/-- The augmentation is natural in maps of coherent diagrams. -/
theorem coherentSimplexAugmentation_naturality {X Y : CoherentSpaceDiagram S} (α : X ⟶ Y) :
    coherentSimplexMap S α ≫ coherentSimplexAugmentation S Y =
      coherentSimplexAugmentation S X ≫
        (Functor.const S.Elementsᵒᵖ).map α.hom.left := by
  apply NatTrans.ext
  funext i
  exact coherentSimplexComponent_snd S α i

end CoherentSimplexDiagrams


/-- The opposite simplex category with its hom universe raised for the
simplicial replacement. The lift leaves its objects and arrows equivalent. -/
abbrev SimplexIndex (S : SSet.{u}) := ULiftHom.{u} S.Elementsᵒᵖ

abbrev simplexRestrictions {S : SSet.{u}} (X : CoherentSpaceDiagram S) :
    SimplexIndex S ⥤ SSet.{u} :=
  ULiftHom.down ⋙ coherentSimplexDiagram S X

/-- The strict topological diagram of realized restrictions. -/
def realizedRestrictions {S : SSet.{u}} (X : CoherentSpaceDiagram S) :
    SimplexIndex S ⥤ TopCat.{u} :=
  simplexRestrictions X ⋙ realization

/-- The induced map of strict topological diagrams. -/
def realizedRestrictionMap {S : SSet.{u}} {X Y : CoherentSpaceDiagram S}
    (α : X ⟶ Y) : realizedRestrictions X ⟶ realizedRestrictions Y :=
  Functor.whiskerRight (Functor.whiskerLeft ULiftHom.down (coherentSimplexMap S α)) realization

/-- The canonical projection on the homotopy colimit. On each replacement
chart it forgets the replacement simplex and projects the initial stage. -/
def coherentSimplexTotalMap {S : SSet.{u}} (X : CoherentSpaceDiagram S) :
    homotopyColimit.{u,u,u}.obj (realizedRestrictions X) ⟶ (coherentHomotopyColimit S).obj X := by
  let F := realizedRestrictions X
  let a := Functor.whiskerLeft ULiftHom.down (coherentSimplexAugmentation S X)
  let Y := (coherentHomotopyColimit S).obj X
  let s (n : SimplexCategory) : replacementDegree.{u,u,u} F (op n) ⟶ Y :=
    TopCat.ofHom (X := replacementDegree.{u,u,u} F (op n)) (Y := Y)
      ⟨fun p ↦ realization.map (a.app p.1.left) p.2,
        continuous_sigma fun c ↦ (realization.map (a.app c.left)).hom.continuous⟩
  refine coend.desc (F := realizationIntegrand (simplicialReplacement.{u,u,u} F))
    (fun n ↦ TopCat.ofHom ((s n).hom.comp ContinuousMap.fst)) ?_
  intro m n f
  ext ⟨⟨c, x⟩, t⟩ : 1
  let d := (nerve (SimplexIndex S)).map f.op c
  let h := initialArrow f.op c
  change realization.map (a.app d.left) (F.map h x) = realization.map (a.app c.left) x
  have he := a.naturality h
  change (simplexRestrictions X).map h ≫ a.app d.left = a.app c.left ≫ 𝟙 X.obj.left at he
  exact ConcreteCategory.congr_hom ((realization.map_comp _ _).symm.trans
    (congrArg realization.map (he.trans (Category.comp_id (a.app c.left))))) x

/-- The strict index of the representable zero-simplex of a vertex. -/
def vertexIndex {S : SSet.{u}} (s : S _⦋0⦌) : SimplexIndex S :=
  ULiftHom.objUp (op (S.elementsMk (op ⦋0⦌) s))

/-- The two orders of pullback describe the same realized stage at a vertex. -/
def vertexStageIso {S : SSet.{u}} (X : CoherentSpaceDiagram S) (s : S _⦋0⦌) :
    realization.obj (coherentStage X s) ≅ (realizedRestrictions X).obj (vertexIndex s) :=
  realization.mapIso (pullbackSymmetry X.obj.hom (SSet.yonedaEquiv.symm s))

def coherentSimplexTotalWeakEquivalence : Prop :=
  ∀ {S : SSet.{u}} (X : CoherentSpaceDiagram S),
    IsWeakEquivalence (coherentSimplexTotalMap X).hom

def coherentSimplexTotalNaturality : Prop :=
  ∀ {S : SSet.{u}} {X Y : CoherentSpaceDiagram S} (α : X ⟶ Y),
    homotopyColimit.{u,u,u}.map (realizedRestrictionMap α) ≫ coherentSimplexTotalMap Y =
      coherentSimplexTotalMap X ≫ (coherentHomotopyColimit S).map α

def coherentSimplexTotalOnVertices : Prop :=
  ∀ {S : SSet.{u}} (X : CoherentSpaceDiagram S) (s : S _⦋0⦌),
    (vertexStageIso X s).hom ≫
      homotopyColimitInclusion.{u,u,u} (realizedRestrictions X) (vertexIndex s) ≫
      coherentSimplexTotalMap X = coherentHomotopyColimitInclusion X s

def coherentSimplexVertexNaturality : Prop :=
  ∀ {S : SSet.{u}} {X Y : CoherentSpaceDiagram S} (α : X ⟶ Y) (s : S _⦋0⦌),
    realization.map (coherentStageMap α s) ≫ (vertexStageIso Y s).hom =
      (vertexStageIso X s).hom ≫ (realizedRestrictionMap α).app (vertexIndex s)

def realizedRestrictionsCartesian : Prop :=
  ∀ {S : SSet.{u}} {X Y : CoherentSpaceDiagram S} (α : X ⟶ Y),
    HasCoherentCartesianTransitions α →
    HasCartesianTransitions.{u,u,u} (realizedRestrictionMap α)

end KTheoryFoundations.CoherentDiagramRestrictionSpec
