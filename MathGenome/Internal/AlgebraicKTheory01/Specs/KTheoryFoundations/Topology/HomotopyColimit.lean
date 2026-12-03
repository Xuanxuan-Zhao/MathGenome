import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.BisimplicialRealization
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.Topology.Homotopy.Contractible

/-! Topological simplicial replacements and realizations, and the left-fibration
model for space-valued coherent diagrams. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u v w

namespace KTheoryFoundations.HomotopyColimitSpec

section Strict

variable {J : Type v} [Category.{w} J]

/-- The arrow from the initial vertex to the first retained vertex of a string. -/
def initialArrow {m n : SimplexCategoryᵒᵖ} (f : n ⟶ m) (c : (nerve J).obj n) :
    c.left ⟶ ((nerve J).map f c).left :=
  c.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0)))

theorem initialArrow_id {n : SimplexCategoryᵒᵖ} (c : (nerve J).obj n) :
    initialArrow (𝟙 n) c = 𝟙 c.left :=
  c.map_id _

theorem initialArrow_comp {l m n : SimplexCategoryᵒᵖ} (f : n ⟶ m) (g : m ⟶ l)
    (c : (nerve J).obj n) :
    initialArrow (f ≫ g) c =
      initialArrow f c ≫ initialArrow g ((nerve J).map f c) := by
  exact c.map_comp _ _

/-- The coproduct of the spaces (X(c(0))) over strings (c : [n] → J). -/
def replacementDegree (X : J ⥤ TopCat.{max u v w}) (n : SimplexCategoryᵒᵖ) :
    TopCat.{max u v w} :=
  TopCat.of (Σ c : (nerve J).obj n, X.obj c.left)

/-- Restrict a string along the simplex operator and transport the point from
its initial vertex to the initial vertex of the restriction. -/
def replacementOperator (X : J ⥤ TopCat.{max u v w}) {m n : SimplexCategoryᵒᵖ}
    (f : n ⟶ m) : replacementDegree.{u,v,w} X n ⟶ replacementDegree.{u,v,w} X m :=
  TopCat.ofHom ⟨fun p ↦ ⟨(nerve J).map f p.1, X.map (initialArrow f p.1) p.2⟩,
    continuous_sigma fun c ↦
      (continuous_sigmaMk (σ := fun d : (nerve J).obj m ↦ X.obj d.left)
        (i := (nerve J).map f c)).comp (X.map (initialArrow f c)).hom.continuous⟩

/-- Bousfield–Kan simplicial replacement of a strict diagram. -/
def simplicialReplacement (X : J ⥤ TopCat.{max u v w}) : SimplicialObject TopCat.{max u v w} where
  obj := replacementDegree.{u,v,w} X
  map := replacementOperator.{u,v,w} X
  map_id n := by
    ext ⟨c, x⟩ : 1
    change (⟨(nerve J).map (𝟙 n) c, X.map (initialArrow (𝟙 n) c) x⟩ :
      Σ c : (nerve J).obj n, X.obj c.left) = ⟨c, x⟩
    apply congrArg (Sigma.mk c)
    exact congrArg (fun k : X.obj c.left ⟶ X.obj c.left ↦ k x)
      ((congrArg X.map (initialArrow_id c)).trans (X.map_id _))
  map_comp f g := by
    ext ⟨c, x⟩ : 1
    change (⟨(nerve J).map (f ≫ g) c, X.map (initialArrow (f ≫ g) c) x⟩ :
      Σ c' : (nerve J).obj _, X.obj c'.left) =
      ⟨(nerve J).map g ((nerve J).map f c),
        X.map (initialArrow g ((nerve J).map f c)) (X.map (initialArrow f c) x)⟩
    apply congrArg (Sigma.mk ((nerve J).map g ((nerve J).map f c)))
    exact congrArg (fun k : X.obj c.left ⟶ X.obj
      ((nerve J).map g ((nerve J).map f c)).left ↦ k x)
      ((congrArg X.map (initialArrow_comp f g c)).trans (X.map_comp _ _))

def replacementMap {X Y : J ⥤ TopCat.{max u v w}} (α : X ⟶ Y) :
    simplicialReplacement.{u,v,w} X ⟶ simplicialReplacement.{u,v,w} Y where
  app n := TopCat.ofHom ⟨fun p ↦ ⟨p.1, α.app p.1.left p.2⟩,
    continuous_sigma fun c ↦ continuous_sigmaMk.comp (α.app c.left).hom.continuous⟩
  naturality n m f := by
    ext ⟨c, x⟩ : 1
    change (⟨(nerve J).map f c, α.app ((nerve J).map f c).left (X.map (initialArrow f c) x)⟩ :
      Σ c' : (nerve J).obj m, Y.obj c'.left) =
      ⟨(nerve J).map f c, Y.map (initialArrow f c) (α.app c.left x)⟩
    exact congrArg (Sigma.mk ((nerve J).map f c))
      (congrArg (fun k : X.obj c.left ⟶ Y.obj ((nerve J).map f c).left ↦ k x)
        (α.naturality (initialArrow f c)))

def replacementFunctor :
    (J ⥤ TopCat.{max u v w}) ⥤ SimplicialObject TopCat.{max u v w} where
  obj := simplicialReplacement.{u,v,w}
  map := replacementMap.{u,v,w}
  map_id _ := by ext n ⟨c, x⟩ : 2; rfl
  map_comp _ _ := by ext n ⟨c, x⟩ : 2; rfl

end Strict

section Realization

/-- Product on point-set topological spaces. The simplex factor is locally
compact Hausdorff, so this product preserves a coproduct in the other factor. -/
def productMap {A B C D : TopCat.{u}} (f : A ⟶ C) (g : B ⟶ D) :
    TopCat.of (A × B) ⟶ TopCat.of (C × D) :=
  TopCat.ofHom (f.hom.prodMap g.hom)

/-- The coend integrand of the ordinary realization of a simplicial space. -/
def realizationIntegrand (X : SimplicialObject TopCat.{u}) :
    SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ TopCat.{u} where
  obj n :=
    { obj := fun m ↦ TopCat.of (X.obj n × SimplexCategory.toTop.obj m)
      map := fun f ↦ productMap (𝟙 (X.obj n)) (SimplexCategory.toTop.map f)
      map_id := fun _ ↦ by rw [SimplexCategory.toTop.map_id]; rfl
      map_comp := fun f g ↦ by rw [Functor.map_comp]; rfl }
  map f :=
    { app := fun m ↦ productMap (X.map f) (𝟙 (SimplexCategory.toTop.obj m))
      naturality := fun _ _ _ ↦ rfl }
  map_id _ := by ext m p : 2; change (X.map (𝟙 _) p.1, p.2) = p; rw [X.map_id]; rfl
  map_comp f g := by ext m p : 2; change (X.map (f ≫ g) p.1, p.2) = _; rw [X.map_comp]; rfl

def realizationIntegrandMap {X Y : SimplicialObject TopCat.{u}} (α : X ⟶ Y) :
    realizationIntegrand X ⟶ realizationIntegrand Y where
  app n :=
    { app := fun m ↦ productMap (α.app n) (𝟙 (SimplexCategory.toTop.obj m))
      naturality := fun _ _ _ ↦ rfl }
  naturality n m f := by
    ext k p : 2
    change (α.app m (X.map f p.1), p.2) = (Y.map f (α.app n p.1), p.2)
    exact congrArg (fun x ↦ (x, p.2))
      (congrArg (fun h : X.obj n ⟶ Y.obj m ↦ h p.1) (α.naturality f))

def realizationIntegrandFunctor :
    SimplicialObject TopCat.{u} ⥤ (SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ TopCat.{u}) where
  obj := realizationIntegrand
  map := realizationIntegrandMap
  map_id _ := by ext n m p : 3; rfl
  map_comp _ _ := by ext n m p : 3; rfl

/-- Realization by the coend of the space of (n)-simplices times (Delta^n). -/
def realizeSimplicialSpace : SimplicialObject TopCat.{u} ⥤ TopCat.{u} :=
  realizationIntegrandFunctor ⋙ coendFunctor _ _

def realizationInclusion (X : SimplicialObject TopCat.{u}) (n : SimplexCategory) :
    TopCat.of (X.obj (op n) × SimplexCategory.toTop.obj n) ⟶ realizeSimplicialSpace.obj X :=
  coend.ι (realizationIntegrand X) n

theorem realizationInclusion_naturality {X Y : SimplicialObject TopCat.{u}} (α : X ⟶ Y)
    (n : SimplexCategory) :
    realizationInclusion X n ≫ realizeSimplicialSpace.map α =
      productMap (α.app (op n)) (𝟙 (SimplexCategory.toTop.obj n)) ≫ realizationInclusion Y n :=
  coend.ι_map (realizationIntegrandMap α) n

end Realization

section Strict

variable {J : Type v} [Category.{w} J]

/-- Homotopy colimit of a strict diagram as the realization of the simplicial replacement. -/
def homotopyColimit :
    (J ⥤ TopCat.{max u v w}) ⥤ TopCat.{max u v w} :=
  replacementFunctor.{u,v,w} ⋙ realizeSimplicialSpace

def stageEntry (X : J ⥤ TopCat.{max u v w}) (j : J) :
    X.obj j ⟶ TopCat.of
      ((simplicialReplacement.{u,v,w} X).obj (op ⦋0⦌) × SimplexCategory.toTop.{max u v w}.obj ⦋0⦌) :=
  TopCat.ofHom ⟨fun x ↦ (⟨ComposableArrows.mk₀ j, x⟩, ⟨default⟩),
    (continuous_sigmaMk (σ := fun c : (nerve J).obj (op ⦋0⦌) ↦ X.obj c.left)
      (i := ComposableArrows.mk₀ j)).prodMk
      (continuous_const (y := (⟨default⟩ : SimplexCategory.toTop.{max u v w}.obj ⦋0⦌)))⟩

def homotopyColimitInclusion (X : J ⥤ TopCat.{max u v w}) (j : J) :
    X.obj j ⟶ homotopyColimit.{u,v,w}.obj X :=
  stageEntry.{u,v,w} X j ≫ realizationInclusion (simplicialReplacement.{u,v,w} X) ⦋0⦌

def homotopyColimitInclusionNaturality : Prop :=
  ∀ {J : Type v} [Category.{w} J] {X Y : J ⥤ TopCat.{max u v w}} (α : X ⟶ Y) (j : J),
    homotopyColimitInclusion.{u,v,w} X j ≫ homotopyColimit.{u,v,w}.map α =
      α.app j ≫ homotopyColimitInclusion.{u,v,w} Y j

set_option backward.isDefEq.respectTransparency false in
theorem homotopyColimitInclusion_naturality :
    homotopyColimitInclusionNaturality.{u,v,w} := by
  intro J _ X Y α j
  change (stageEntry.{u,v,w} X j ≫ realizationInclusion _ ⦋0⦌) ≫
    realizeSimplicialSpace.map (replacementMap.{u,v,w} α) =
      α.app j ≫ stageEntry.{u,v,w} Y j ≫ realizationInclusion _ ⦋0⦌
  rw [Category.assoc, realizationInclusion_naturality, ← Category.assoc, ← Category.assoc]
  congr 1

/-- The map on homotopy fibers induced by the strict square of stage and
homotopy-colimit maps. -/
def homotopyColimitFiberMap {X Y : J ⥤ TopCat.{max u v w}} (α : X ⟶ Y) (j : J)
    (y : Y.obj j) :
    C(TopologyModelSpec.HomotopyFiber (α.app j).hom y,
      TopologyModelSpec.HomotopyFiber (homotopyColimit.{u,v,w}.map α).hom (homotopyColimitInclusion.{u,v,w} Y j y)) :=
  TopologyModelSpec.fiberMap (homotopyColimitInclusion.{u,v,w} X j).hom
    (homotopyColimitInclusion.{u,v,w} Y j).hom
    (congrArg TopCat.Hom.hom (homotopyColimitInclusion_naturality.{u,v,w} α j).symm) y

end Strict

section Coherent

/-- The covariant horn-lifting condition. A left fibration represents a
space-valued homotopy-coherent diagram by its category of elements. -/
def IsLeftFibration {E S : SSet.{u}} (p : E ⟶ S) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 1)), i < Fin.last n →
    HasLiftingProperty (SSet.horn n i).ι p

/-- Left fibrations lift a simplicial cylinder with its initial end and the
cylinder of a specified subcomplex already prescribed. -/
def leftFibrationLiftsRelativeCylinder : Prop :=
  ∀ (X : SSet.{u}) (A : X.Subcomplex) {E T : SSet.{u}} (p : E ⟶ T),
    IsLeftFibration p → HasLiftingProperty (A.unionProd (SSet.horn 1 0)).ι p

/-- Space-valued coherent diagrams on a small simplicial index are left
fibrations over that index. Their maps are maps over the index. -/
abbrev CoherentSpaceDiagram (S : SSet.{u}) :=
  ObjectProperty.FullSubcategory (fun E : Over S ↦ IsLeftFibration E.hom)

/-- The groupoid completion of a simplicial category-of-elements model,
presented as a topological homotopy type. -/
abbrev groupoidCompletion : SSet.{u} ⥤ TopCat.{u} := TopologyModelSpec.realization

/-- The coherent homotopy colimit is the groupoid completion of the total
simplicial set of the left fibration. -/
def coherentHomotopyColimit (S : SSet.{u}) : CoherentSpaceDiagram S ⥤ TopCat.{u} :=
  ObjectProperty.ι _ ⋙ Over.forget S ⋙ groupoidCompletion

variable {S : SSet.{u}}

/-- The simplicial fiber at an index vertex presents the value of the diagram. -/
def coherentStage (X : CoherentSpaceDiagram S) (s : S _⦋0⦌) : SSet.{u} :=
  pullback X.obj.hom (SSet.yonedaEquiv.symm s)

def coherentStageMap {X Y : CoherentSpaceDiagram S} (α : X ⟶ Y) (s : S _⦋0⦌) :
    coherentStage X s ⟶ coherentStage Y s :=
  pullback.map X.obj.hom (SSet.yonedaEquiv.symm s) Y.obj.hom (SSet.yonedaEquiv.symm s)
    α.hom.left (𝟙 _) (𝟙 _) (by simp) (by simp)

def coherentHomotopyColimitInclusion (X : CoherentSpaceDiagram S) (s : S _⦋0⦌) :
    groupoidCompletion.obj (coherentStage X s) ⟶ (coherentHomotopyColimit S).obj X :=
  groupoidCompletion.map (pullback.fst X.obj.hom (SSet.yonedaEquiv.symm s))

def coherentInclusionNaturality : Prop :=
  ∀ {S : SSet.{u}} {X Y : CoherentSpaceDiagram S} (α : X ⟶ Y) (s : S _⦋0⦌),
    coherentHomotopyColimitInclusion X s ≫ (coherentHomotopyColimit S).map α =
      groupoidCompletion.map (coherentStageMap α s) ≫ coherentHomotopyColimitInclusion Y s

set_option backward.isDefEq.respectTransparency false in
theorem coherentInclusion_naturality : coherentInclusionNaturality.{u} := by
  intro S X Y α s
  change groupoidCompletion.map (pullback.fst _ _) ≫ groupoidCompletion.map α.hom.left =
    groupoidCompletion.map (coherentStageMap α s) ≫ groupoidCompletion.map (pullback.fst _ _)
  rw [← groupoidCompletion.map_comp, ← groupoidCompletion.map_comp]
  congr 1
  symm
  apply pullback.lift_fst

/-- The canonical map of path homotopy fibers over a point of the realized
stage and its image in the coherent homotopy colimit. -/
def coherentHomotopyColimitFiberMap {X Y : CoherentSpaceDiagram S}
    (α : X ⟶ Y) (s : S _⦋0⦌) (y : groupoidCompletion.obj (coherentStage Y s)) :
    C(TopologyModelSpec.HomotopyFiber (groupoidCompletion.map (coherentStageMap α s)).hom y,
      TopologyModelSpec.HomotopyFiber ((coherentHomotopyColimit S).map α).hom
        (coherentHomotopyColimitInclusion Y s y)) :=
  TopologyModelSpec.fiberMap (coherentHomotopyColimitInclusion X s).hom
    (coherentHomotopyColimitInclusion Y s).hom
    (congrArg TopCat.Hom.hom (coherentInclusion_naturality α s).symm) y

end Coherent

section CoherentStrictification

set_option backward.isDefEq.respectTransparency false

variable {D : Type u} [Category.{u} D]

private def sliceNerveProjection (D : Type u) [Category.{u} D] :
    Over.mapFunctor D ⋙ nerveFunctor ⟶ (Functor.const D).obj (nerve D) where
  app d := nerveMap (Over.forget d)
  naturality d e f := by
    change nerveMap (Over.map f) ≫ nerveMap (Over.forget e) = nerveMap (Over.forget d) ≫ 𝟙 (nerve D)
    rw [Category.comp_id]
    rfl

/-- The strict diagram obtained by pulling the coherent category of elements
back to the nerves of the slice categories over the stages. -/
def coherentStrictReplacement (X : CoherentSpaceDiagram (nerve D)) : D ⥤ SSet.{u} :=
  Over.lift (Over.mapFunctor D ⋙ nerveFunctor) (sliceNerveProjection D) ⋙
    Over.pullback X.obj.hom ⋙ Over.forget X.obj.left

/-- The projections of the strict stages assemble into a map to the total
simplicial set of the coherent diagram. -/
def coherentStrictAugmentation (X : CoherentSpaceDiagram (nerve D)) :
    coherentStrictReplacement X ⟶ (Functor.const D).obj X.obj.left where
  app d := pullback.snd (nerveMap (Over.forget d)) X.obj.hom
  naturality d e f := by
    change (coherentStrictReplacement X).map f ≫ pullback.snd (nerveMap (Over.forget e)) X.obj.hom =
      pullback.snd (nerveMap (Over.forget d)) X.obj.hom ≫ 𝟙 X.obj.left
    rw [Category.comp_id]
    exact Over.w ((Over.pullback X.obj.hom).map
      ((Over.lift (Over.mapFunctor D ⋙ nerveFunctor) (sliceNerveProjection D)).map f))

/-- The map from a coherent stage to its strict replacement is induced by
the identity object of the corresponding slice category. -/
def coherentStrictStageMap (X : CoherentSpaceDiagram (nerve D)) (d : D) :
    coherentStage X (ComposableArrows.mk₀ d) ⟶ (coherentStrictReplacement X).obj d :=
  pullback.lift
    (pullback.snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (Over.mk (𝟙 d))))
    (pullback.fst _ _)
    (by
      change (pullback.snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (Over.mk (𝟙 d)))) ≫
          nerveMap (Over.forget d) = pullback.fst _ _ ≫ X.obj.hom
      rw [Category.assoc, SSet.yonedaEquiv_symm_comp, nerveMap_app_mk₀]
      exact pullback.condition.symm)

def coherentStrictStageProjection : Prop :=
  ∀ {D : Type u} [Category.{u} D] (X : CoherentSpaceDiagram (nerve D)) (d : D),
    coherentStrictStageMap X d ≫ (coherentStrictAugmentation X).app d =
      pullback.fst X.obj.hom (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ d))

/-- The slice projection of the strict replacement remains a left fibration. -/
def coherentStrictSliceLeftFibration : Prop :=
  ∀ {D : Type u} [Category.{u} D] (X : CoherentSpaceDiagram (nerve D)) (d : D),
    IsLeftFibration (pullback.fst (nerveMap (Over.forget d)) X.obj.hom)

/-- The coherent stage is the actual fiber of the slice projection at the
terminal object of the slice category. -/
def coherentStrictStagePullback : Prop :=
  ∀ {D : Type u} [Category.{u} D] (X : CoherentSpaceDiagram (nerve D)) (d : D),
    IsPullback (coherentStrictStageMap X d)
      (pullback.snd X.obj.hom (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ d)))
      (pullback.fst (nerveMap (Over.forget d)) X.obj.hom)
      (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (Over.mk (𝟙 d))))

def coherentStrictStageMono : Prop :=
  ∀ {D : Type u} [Category.{u} D] (X : CoherentSpaceDiagram (nerve D)) (d : D),
    Mono (coherentStrictStageMap X d)

open MonoidalCategory in
/-- The canonical coherent stage inclusion into its strict replacement has
a simplicial deformation onto the coherent stage. -/
def coherentStrictStageSimplicialDeformation : Prop :=
  ∀ {D : Type u} [Category.{u} D] (X : CoherentSpaceDiagram (nerve D)) (d : D),
    let E := (coherentStrictReplacement X).obj d
    let i := coherentStrictStageMap X d
    ∃ (r : E ⟶ coherentStage X (ComposableArrows.mk₀ d)) (H : E ⊗ Δ[1] ⟶ E),
      i ≫ r = 𝟙 _ ∧ SSet.ι₀ ≫ H = 𝟙 E ∧ SSet.ι₁ ≫ H = r ≫ i

def coherentStrictStageWeakEquivalence : Prop :=
  ∀ {D : Type u} [Category.{u} D] (X : CoherentSpaceDiagram (nerve D)) (d : D),
    TopologyModelSpec.IsWeakEquivalence
      (TopologyModelSpec.realization.map (coherentStrictStageMap X d)).hom

/-- The comparison from the strict replacement to the coherent homotopy
colimit is the realization of the stage augmentations on each replacement
summand. -/
def coherentStrictTotalMap (X : CoherentSpaceDiagram (nerve D)) :
    homotopyColimit.{u,u,u}.obj (coherentStrictReplacement X ⋙ TopologyModelSpec.realization) ⟶
      (coherentHomotopyColimit (nerve D)).obj X := by
  let F := coherentStrictReplacement X ⋙ TopologyModelSpec.realization
  let a := coherentStrictAugmentation X
  let Y := (coherentHomotopyColimit (nerve D)).obj X
  let s (n : SimplexCategory) : replacementDegree.{u,u,u} F (op n) ⟶ Y :=
    TopCat.ofHom (X := replacementDegree.{u,u,u} F (op n)) (Y := Y)
      ⟨fun p ↦ TopologyModelSpec.realization.map (a.app p.1.left) p.2,
        continuous_sigma fun c ↦ (TopologyModelSpec.realization.map (a.app c.left)).hom.continuous⟩
  refine coend.desc (F := realizationIntegrand (simplicialReplacement.{u,u,u} F))
    (fun n ↦ TopCat.ofHom ((s n).hom.comp ContinuousMap.fst)) ?_
  intro m n f
  ext ⟨⟨c, x⟩, t⟩ : 1
  let d := (nerve D).map f.op c
  let h := initialArrow f.op c
  change TopologyModelSpec.realization.map (a.app d.left) (F.map h x) =
    TopologyModelSpec.realization.map (a.app c.left) x
  have he := a.naturality h
  change (coherentStrictReplacement X).map h ≫ a.app d.left = a.app c.left ≫ 𝟙 X.obj.left at he
  exact ConcreteCategory.congr_hom ((TopologyModelSpec.realization.map_comp _ _).symm.trans
    (congrArg TopologyModelSpec.realization.map (he.trans (Category.comp_id (a.app c.left))))) x

def coherentStrictTotalWeakEquivalence : Prop :=
  ∀ {D : Type u} [Category.{u} D] (X : CoherentSpaceDiagram (nerve D)),
    TopologyModelSpec.IsWeakEquivalence (coherentStrictTotalMap X).hom

def coherentStrictTotalOnStages : Prop :=
  ∀ {D : Type u} [Category.{u} D] (X : CoherentSpaceDiagram (nerve D)) (d : D),
    TopologyModelSpec.realization.map (coherentStrictStageMap X d) ≫
        homotopyColimitInclusion.{u,u,u} (coherentStrictReplacement X ⋙ TopologyModelSpec.realization) d ≫
        coherentStrictTotalMap X =
      coherentHomotopyColimitInclusion X (ComposableArrows.mk₀ d)

private def coherentStrictReplacementComponent {X Y : CoherentSpaceDiagram (nerve D)}
    (f : X ⟶ Y) (d : D) : (coherentStrictReplacement X).obj d ⟶ (coherentStrictReplacement Y).obj d :=
  pullback.lift (pullback.fst (nerveMap (Over.forget d)) X.obj.hom)
    (pullback.snd (nerveMap (Over.forget d)) X.obj.hom ≫ f.hom.left)
    (by
      rw [Category.assoc, Over.w f.hom]
      exact pullback.condition)

private theorem coherentStrictReplacement_map_fst (X : CoherentSpaceDiagram (nerve D)) {d e : D}
    (g : d ⟶ e) :
    (coherentStrictReplacement X).map g ≫ pullback.fst (nerveMap (Over.forget e)) X.obj.hom =
      pullback.fst (nerveMap (Over.forget d)) X.obj.hom ≫ nerveMap (Over.map g) :=
  pullback.lift_fst _ _ _

private theorem coherentStrictReplacement_map_snd (X : CoherentSpaceDiagram (nerve D)) {d e : D}
    (g : d ⟶ e) :
    (coherentStrictReplacement X).map g ≫ pullback.snd (nerveMap (Over.forget e)) X.obj.hom =
      pullback.snd (nerveMap (Over.forget d)) X.obj.hom :=
  pullback.lift_snd _ _ _

private theorem coherentStrictReplacementComponent_fst {X Y : CoherentSpaceDiagram (nerve D)}
    (f : X ⟶ Y) (d : D) :
    coherentStrictReplacementComponent f d ≫ pullback.fst (nerveMap (Over.forget d)) Y.obj.hom =
      pullback.fst (nerveMap (Over.forget d)) X.obj.hom :=
  pullback.lift_fst _ _ _

private theorem coherentStrictReplacementComponent_snd {X Y : CoherentSpaceDiagram (nerve D)}
    (f : X ⟶ Y) (d : D) :
    coherentStrictReplacementComponent f d ≫ pullback.snd (nerveMap (Over.forget d)) Y.obj.hom =
      pullback.snd (nerveMap (Over.forget d)) X.obj.hom ≫ f.hom.left :=
  pullback.lift_snd _ _ _

/-- A morphism of coherent diagrams induces the strict natural transformation
of the pullbacks over the same slice nerves. -/
def coherentStrictReplacementMap {X Y : CoherentSpaceDiagram (nerve D)}
    (f : X ⟶ Y) : coherentStrictReplacement X ⟶ coherentStrictReplacement Y where
  app d := coherentStrictReplacementComponent f d
  naturality d e g := by
    apply pullback.hom_ext
    · change ((coherentStrictReplacement X).map g ≫ coherentStrictReplacementComponent f e) ≫
          pullback.fst (nerveMap (Over.forget e)) Y.obj.hom =
        (coherentStrictReplacementComponent f d ≫ (coherentStrictReplacement Y).map g) ≫
          pullback.fst (nerveMap (Over.forget e)) Y.obj.hom
      simp only [Category.assoc, coherentStrictReplacementComponent_fst, coherentStrictReplacement_map_fst,
        (reassoc_of% coherentStrictReplacementComponent_fst)]
    · change ((coherentStrictReplacement X).map g ≫ coherentStrictReplacementComponent f e) ≫
          pullback.snd (nerveMap (Over.forget e)) Y.obj.hom =
        (coherentStrictReplacementComponent f d ≫ (coherentStrictReplacement Y).map g) ≫
          pullback.snd (nerveMap (Over.forget e)) Y.obj.hom
      simp only [Category.assoc, coherentStrictReplacementComponent_snd, coherentStrictReplacement_map_snd,
        (reassoc_of% coherentStrictReplacement_map_snd)]

def coherentStrictStageNaturality : Prop :=
  ∀ {D : Type u} [Category.{u} D] {X Y : CoherentSpaceDiagram (nerve D)} (f : X ⟶ Y) (d : D),
    coherentStageMap f (ComposableArrows.mk₀ d) ≫ coherentStrictStageMap Y d =
      coherentStrictStageMap X d ≫ (coherentStrictReplacementMap f).app d

def coherentStrictTotalNaturality : Prop :=
  ∀ {D : Type u} [Category.{u} D] {X Y : CoherentSpaceDiagram (nerve D)} (f : X ⟶ Y),
    homotopyColimit.{u,u,u}.map (Functor.whiskerRight (coherentStrictReplacementMap f)
      TopologyModelSpec.realization) ≫ coherentStrictTotalMap Y =
      coherentStrictTotalMap X ≫ (coherentHomotopyColimit (nerve D)).map f

/-- Following the two comparison squares gives the original point and path
in the coherent total fiber over the stage point. -/
def coherentStrictComparisonOnStageFibers : Prop :=
  ∀ (hs : coherentStrictStageNaturality.{u}) (ht : coherentStrictTotalNaturality.{u})
    {D : Type u} [Category.{u} D] {X Y : CoherentSpaceDiagram (nerve D)} (f : X ⟶ Y) (d : D),
    let v := ComposableArrows.mk₀ d
    let r := TopologyModelSpec.realization
    let sX := r.map (coherentStrictStageMap X d)
    let sY := r.map (coherentStrictStageMap Y d)
    let a := Functor.whiskerRight (coherentStrictReplacementMap f) r
    let f₀ := r.map (coherentStageMap f v)
    ∀ (y : groupoidCompletion.obj (coherentStage Y v))
      (z : TopologyModelSpec.HomotopyFiber f₀.hom y),
      let zStage := TopologyModelSpec.fiberMap sX.hom sY.hom
        (congrArg TopCat.Hom.hom ((r.map_comp _ _).symm.trans
          ((congrArg r.map (hs f d)).trans (r.map_comp _ _)))) y z
      let zTotal := homotopyColimitFiberMap.{u,u,u} a d (sY y) zStage
      let yTotal := homotopyColimitInclusion.{u,u,u} (coherentStrictReplacement Y ⋙ r) d (sY y)
      let w := TopologyModelSpec.fiberMap (coherentStrictTotalMap X).hom (coherentStrictTotalMap Y).hom
        (congrArg TopCat.Hom.hom (ht f)) yTotal zTotal
      w.val = (coherentHomotopyColimitFiberMap f v y z).val

def coherentStrictReplacementMapType := type_of% (@coherentStrictReplacementMap)

def coherentStrictReplacementType := type_of% (@coherentStrictReplacement)
def coherentStrictAugmentationType := type_of% (@coherentStrictAugmentation)
def coherentStrictStageMapType := type_of% (@coherentStrictStageMap)
def coherentStrictTotalMapType := type_of% (@coherentStrictTotalMap)

end CoherentStrictification



section SimplicialComparison

set_option backward.isDefEq.respectTransparency false in
/-- A simplex of the nerve of the opposite simplex category determines a
simplex in its initial degree, by taking the first vertex in each degree and
mapping it into that initial degree. -/
def firstVertexSimplex {n : SimplexCategory}
    (c : ComposableArrows SimplexCategoryᵒᵖ n.len) : n ⟶ c.left.unop :=
  SimplexCategory.Hom.mk
    { toFun := fun i ↦ (c.map (homOfLE (Fin.zero_le i))).unop.toOrderHom 0
      monotone' := by
        intro i j h
        have he : c.map (homOfLE (Fin.zero_le j)) =
            c.map (homOfLE (Fin.zero_le i)) ≫ c.map (homOfLE h) := c.map_comp _ _
        change (c.map (homOfLE (Fin.zero_le i))).unop.toOrderHom 0 ≤
          (c.map (homOfLE (Fin.zero_le j))).unop.toOrderHom 0
        rw [he]
        exact (c.map (homOfLE (Fin.zero_le i))).unop.toOrderHom.monotone (Fin.zero_le _) }

set_option backward.isDefEq.respectTransparency false in
theorem firstVertexSimplex_naturality {m n : SimplexCategory} (f : m ⟶ n)
    (c : (nerve SimplexCategoryᵒᵖ).obj (op n)) :
    firstVertexSimplex ((nerve SimplexCategoryᵒᵖ).map f.op c) ≫ (initialArrow f.op c).unop =
      f ≫ firstVertexSimplex c := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change (c.map (homOfLE (Fin.zero_le (f.toOrderHom 0)))).unop.toOrderHom
      ((c.map (homOfLE (f.toOrderHom.monotone (Fin.zero_le i)))).unop.toOrderHom 0) =
    (c.map (homOfLE (Fin.zero_le (f.toOrderHom i)))).unop.toOrderHom 0
  exact congrArg (fun k : c.left ⟶ c.obj (f.toOrderHom i) ↦ k.unop.toOrderHom 0)
    (c.map_comp (homOfLE (Fin.zero_le (f.toOrderHom 0)))
      (homOfLE (f.toOrderHom.monotone (Fin.zero_le i)))).symm

/-- On a composable string in the simplex category, the comparison into
ordinary realization uses its first-vertex simplex and keeps the initial
degree's space coordinate. -/
def simplicialComparisonComponent (X : SimplicialObject TopCat.{u}) (n : SimplexCategory) :
    TopCat.of ((simplicialReplacement.{u,0,0} X).obj (op n) × SimplexCategory.toTop.obj n) ⟶
      realizeSimplicialSpace.obj X :=
  TopCat.ofHom ⟨fun p ↦ realizationInclusion X p.1.1.left.unop
      (p.1.2, SimplexCategory.toTop.map (firstVertexSimplex p.1.1) p.2), by
    let h := Homeomorph.sigmaProdDistrib
      (X := fun c : (nerve SimplexCategoryᵒᵖ).obj (op n) ↦ X.obj c.left)
      (Y := SimplexCategory.toTop.{u}.obj n)
    let F : (Σ c : (nerve SimplexCategoryᵒᵖ).obj (op n),
        X.obj c.left × SimplexCategory.toTop.{u}.obj n) → realizeSimplicialSpace.obj X :=
      fun p ↦ realizationInclusion X p.1.left.unop
        (p.2.1, SimplexCategory.toTop.map (firstVertexSimplex p.1) p.2.2)
    have hF : Continuous F := continuous_sigma fun c ↦
      (realizationInclusion X c.left.unop).hom.continuous.comp
        (continuous_fst.prodMk ((SimplexCategory.toTop.map
          (firstVertexSimplex c)).hom.continuous.comp continuous_snd))
    exact hF.comp h.continuous⟩

set_option backward.isDefEq.respectTransparency false in
theorem simplicialComparisonComponent_condition (X : SimplicialObject TopCat.{u})
    {m n : SimplexCategory} (f : m ⟶ n) :
    ((realizationIntegrand (simplicialReplacement.{u,0,0} X)).map f.op).app m ≫
        simplicialComparisonComponent X m =
      ((realizationIntegrand (simplicialReplacement.{u,0,0} X)).obj (op n)).map f ≫
        simplicialComparisonComponent X n := by
  ext ⟨⟨c, x⟩, t⟩ : 1
  let d := (nerve SimplexCategoryᵒᵖ).map f.op c
  let a := (initialArrow f.op c).unop
  change realizationInclusion X d.left.unop
        (X.map a.op x, SimplexCategory.toTop.map (firstVertexSimplex d) t) =
    realizationInclusion X c.left.unop
      (x, SimplexCategory.toTop.map (firstVertexSimplex c) (SimplexCategory.toTop.map f t))
  let p : TopCat.of (X.obj (op c.left.unop) × SimplexCategory.toTop.{u}.obj d.left.unop) :=
    (x, SimplexCategory.toTop.map (firstVertexSimplex d) t)
  have h := congrArg (fun k :
    ((realizationIntegrand X).obj (op c.left.unop)).obj d.left.unop ⟶
      coend (realizationIntegrand X) ↦ k p) (coend.condition (realizationIntegrand X) a)
  change realizationInclusion X d.left.unop
        (X.map a.op x, SimplexCategory.toTop.map (firstVertexSimplex d) t) =
    realizationInclusion X c.left.unop (x, SimplexCategory.toTop.map a
        (SimplexCategory.toTop.map (firstVertexSimplex d) t)) at h
  refine h.trans ?_
  congr 2
  exact congrArg (fun k : SimplexCategory.toTop.{u}.obj m ⟶
      SimplexCategory.toTop.{u}.obj c.left.unop ↦ k t)
    ((SimplexCategory.toTop.map_comp (firstVertexSimplex d) a).symm.trans
      ((congrArg SimplexCategory.toTop.map (firstVertexSimplex_naturality f c)).trans
        (SimplexCategory.toTop.map_comp f (firstVertexSimplex c))))

/-- The canonical comparison from the simplicial-replacement realization of a
simplex-indexed diagram to its ordinary realization. -/
def simplicialHomotopyColimitComparison (X : SimplicialObject TopCat.{u}) :
    homotopyColimit.{u,0,0}.obj X ⟶ realizeSimplicialSpace.obj X :=
  coend.desc (F := realizationIntegrand (simplicialReplacement.{u,0,0} X))
    (simplicialComparisonComponent X) (fun _ _ f ↦ simplicialComparisonComponent_condition X f)

def simplicialComparisonNaturality : Prop :=
  ∀ {X Y : SimplicialObject TopCat.{u}} (α : X ⟶ Y),
    simplicialHomotopyColimitComparison X ≫ realizeSimplicialSpace.map α =
      homotopyColimit.{u,0,0}.map α ≫ simplicialHomotopyColimitComparison Y

/-- The first vertex of the topological (n)-simplex, in the standard
coordinates used by geometric realization. -/
def simplexFirstVertex (n : SimplexCategory) : SimplexCategory.toTop.{u}.obj n :=
  ⟨Convexity.StdSimplex.single 0⟩

def simplicialComparisonOnStages : Prop :=
  ∀ (X : SimplicialObject TopCat.{u}) (n : SimplexCategory) (x : X.obj (op n)),
    simplicialHomotopyColimitComparison X (homotopyColimitInclusion.{u,0,0} X (op n) x) =
      realizationInclusion X n (x, simplexFirstVertex n)

/-- Inclusion of a degree at its first vertex in the ordinary realization. -/
def realizedStageInclusion (X : SimplicialObject TopCat.{u}) (n : SimplexCategory) :
    X.obj (op n) ⟶ realizeSimplicialSpace.obj X :=
  TopCat.ofHom ⟨fun x ↦ (x, simplexFirstVertex n), continuous_id.prodMk continuous_const⟩ ≫
    realizationInclusion X n

theorem realizedStageInclusion_naturality {X Y : SimplicialObject TopCat.{u}} (α : X ⟶ Y)
    (n : SimplexCategory) :
    realizedStageInclusion X n ≫ realizeSimplicialSpace.map α =
      α.app (op n) ≫ realizedStageInclusion Y n := by
  unfold realizedStageInclusion
  rw [Category.assoc, realizationInclusion_naturality, ← Category.assoc, ← Category.assoc]
  rfl

/-- The canonical map from the stage fiber to the fiber of the ordinarily
realized projection. -/
def realizedStageFiberMap {X Y : SimplicialObject TopCat.{u}} (α : X ⟶ Y)
    (n : SimplexCategory) (y : Y.obj (op n)) :
    C(TopologyModelSpec.HomotopyFiber (α.app (op n)).hom y,
      TopologyModelSpec.HomotopyFiber (realizeSimplicialSpace.map α).hom
        (realizedStageInclusion Y n y)) :=
  TopologyModelSpec.fiberMap (realizedStageInclusion X n).hom (realizedStageInclusion Y n).hom
    (congrArg TopCat.Hom.hom (realizedStageInclusion_naturality α n).symm) y

/-- Apply the strict-to-ordinary comparison to both coordinates of a path
fiber. Its basepoint is the image of the given strict homotopy-colimit point. -/
def comparisonOnFiber (h : simplicialComparisonNaturality.{u})
    {X Y : SimplicialObject TopCat.{u}} (α : X ⟶ Y) (y : homotopyColimit.{u,0,0}.obj Y) :
    C(TopologyModelSpec.HomotopyFiber (homotopyColimit.{u,0,0}.map α).hom y,
      TopologyModelSpec.HomotopyFiber (realizeSimplicialSpace.map α).hom
        (simplicialHomotopyColimitComparison Y y)) :=
  TopologyModelSpec.fiberMap (simplicialHomotopyColimitComparison X).hom
    (simplicialHomotopyColimitComparison Y).hom
    (congrArg TopCat.Hom.hom (h α).symm) y

/-- The two routes from the stage fiber have the same point and path in the
ordinary realization. The comparison on stages identifies their endpoints. -/
def simplicialComparisonOnStageFibers : Prop :=
  ∀ (h : simplicialComparisonNaturality.{u}) {X Y : SimplicialObject TopCat.{u}}
    (α : X ⟶ Y) (n : SimplexCategory) (y : Y.obj (op n))
    (p : TopologyModelSpec.HomotopyFiber (α.app (op n)).hom y),
    (comparisonOnFiber h α _ (homotopyColimitFiberMap.{u,0,0} α (op n) y p)).val =
      (realizedStageFiberMap α n y p).val

def simplicialComparisonOnPathComponents : Prop :=
  ∀ B : SimplicialObject SSet.{u},
    Function.Bijective (TopologyModelSpec.piZeroMap
      (simplicialHomotopyColimitComparison (B ⋙ TopologyModelSpec.realization)).hom)

/-- This is the weak-equivalence comparison for simplicial spaces obtained
by realizing each degree of a simplicial object in simplicial sets.
The two functors use the same ordinary and strict realizations as the
canonical stage fiber maps. -/
def simplicialComparisonForRealizedSimplicialSets : Prop :=
  ∀ B : SimplicialObject SSet.{u},
    TopologyModelSpec.IsWeakEquivalence
      (simplicialHomotopyColimitComparison (B ⋙ TopologyModelSpec.realization)).hom

end SimplicialComparison

/-- The simplicial space obtained by giving each set of simplices the
discrete topology. -/
abbrev discreteSimplicialSpace (X : SSet.{u}) : SimplicialObject TopCat.{u} :=
  X ⋙ TopCat.discrete

def discreteSimplexEntry {X : SSet.{u}} {n : SimplexCategory} (a : X.obj (op n)) :
    SimplexCategory.toTop.obj n ⟶
      TopCat.of ((discreteSimplicialSpace X).obj (op n) × SimplexCategory.toTop.obj n) :=
  TopCat.ofHom ⟨fun t ↦ (a, t), continuous_const.prodMk continuous_id⟩

def discreteRealizationComparison : Prop :=
  ∀ X : SSet.{u}, ∃ e : (realizeSimplicialSpace.obj (discreteSimplicialSpace X)) ≅
      TopologyModelSpec.realization.obj X,
    ∀ (n : SimplexCategory) (a : X.obj (op n)),
      discreteSimplexEntry a ≫ realizationInclusion (discreteSimplicialSpace X) n ≫ e.hom =
        TopologyModelSpec.simplexMap a

section DiscreteDiagrams

variable {J : Type v} [Category.{w} J]

/-- The functor which equips all the values of a set-valued diagram with the
discrete topology. -/
abbrev discretizeDiagram :
    (J ⥤ Type (max u v w)) ⥤ (J ⥤ TopCat.{max u v w}) :=
  (Functor.whiskeringRight _ _ _).obj TopCat.discrete

/-- Groupoid completion of the category of elements, for a diagram of sets. -/
abbrev elementsCompletion :
    (J ⥤ Type (max u v w)) ⥤ TopCat.{max u v w} :=
  Functor.elementsFunctor ⋙ TopologyModelSpec.classifyingSpace

/-- The simplicial replacement of a discrete diagram realizes to the
classifying space of its category of elements, naturally in the diagram.
Each stage element corresponds to the indicated object of that category. -/
def discreteDiagramComparison : Prop :=
  ∀ {J : Type v} [Category.{w} J],
    ∃ e : discretizeDiagram.{u,v,w} ⋙ homotopyColimit.{u,v,w} ≅
        elementsCompletion.{u,v,w} (J := J),
      ∀ (F : J ⥤ Type (max u v w)) (j : J) (x : F.obj j),
        e.hom.app F (homotopyColimitInclusion.{u,v,w} (F ⋙ TopCat.discrete) j x) =
          TopologyModelSpec.classifyingVertex (F.elementsMk j x)

/-- The nerve of the category of elements of a set-valued diagram
represents it as a left fibration over the nerve of the index category. -/
def discreteElementsLeftFibration : Prop :=
  ∀ {D : Type u} [Category.{u} D] (F : D ⥤ Type u),
    IsLeftFibration (nerveMap (Functor.Elements.π F))

end DiscreteDiagrams

section DiscreteCoherentStages

variable {D : Type u} [Category.{u} D]

/-- Interpret the category of elements of a set-valued diagram as an object
of the coherent diagram model. -/
def coherentElements (h : discreteElementsLeftFibration.{u}) (F : D ⥤ Type u) :
    CoherentSpaceDiagram (nerve D) :=
  ⟨Over.mk (nerveMap (Functor.Elements.π F)), h F⟩

/-- The constant string at an element in the stage indexed by `d`. -/
def coherentDiscreteStageEntry (F : D ⥤ Type u) (d : D) :
    (Functor.const SimplexCategoryᵒᵖ).obj (F.obj d) ⟶ nerve F.Elements where
  app k := ↾fun x ↦ (Functor.const (Fin (k.unop.len + 1))).obj (F.elementsMk d x)
  naturality _ _ _ := rfl

/-- The simplicial fiber of the nerve of the category of elements over the
vertex `d` is the constant simplicial set on the original stage. -/
def coherentDiscreteStageComparison : Prop :=
  ∀ (h : discreteElementsLeftFibration.{u}) {D : Type u} [Category.{u} D]
    (F : D ⥤ Type u) (d : D),
    ∃ e : (Functor.const SimplexCategoryᵒᵖ).obj (F.obj d) ≅
        coherentStage (coherentElements h F) (ComposableArrows.mk₀ d),
      e.hom ≫ pullback.fst _ _ = coherentDiscreteStageEntry F d

/-- On discrete inputs the strict and coherent models give the same stage
inclusions, through isomorphisms on the stages and on the total space. -/
def coherentDiscreteComparisonOnStages : Prop :=
  ∀ (h : discreteElementsLeftFibration.{u}) {D : Type u} [Category.{u} D]
    (F : D ⥤ Type u),
    ∃ (e : homotopyColimit.{u,u,u}.obj (F ⋙ TopCat.discrete) ≅
        (coherentHomotopyColimit (nerve D)).obj (coherentElements h F))
      (stage : ∀ d : D, (F ⋙ TopCat.discrete).obj d ≅
        groupoidCompletion.obj (coherentStage (coherentElements h F) (ComposableArrows.mk₀ d))),
      ∀ d : D,
        (stage d).hom ≫ coherentHomotopyColimitInclusion (coherentElements h F)
            (ComposableArrows.mk₀ d) =
          homotopyColimitInclusion.{u,u,u} (F ⋙ TopCat.discrete) d ≫ e.hom

end DiscreteCoherentStages

section SimplicialSetReplacement

set_option backward.isDefEq.respectTransparency false

variable {J : Type v} [Category.{w} J]

abbrev replacementSetSummand (X : J ⥤ SSet.{max u v w}) (n : SimplexCategoryᵒᵖ)
    (c : (nerve J).obj n) : SSet.{max u v w} :=
  X.obj c.left

abbrev replacementSetDegree (X : J ⥤ SSet.{max u v w}) (n : SimplexCategoryᵒᵖ) :
    SSet.{max u v w} :=
  ∐ replacementSetSummand.{u,v,w} X n

def replacementSetOperator (X : J ⥤ SSet.{max u v w}) {m n : SimplexCategoryᵒᵖ}
    (f : n ⟶ m) : replacementSetDegree.{u,v,w} X n ⟶ replacementSetDegree.{u,v,w} X m :=
  Sigma.desc fun c ↦ X.map (initialArrow f c) ≫
    Sigma.ι (replacementSetSummand.{u,v,w} X m) ((nerve J).map f c)

/-- The simplicial replacement in simplicial sets, with its nerve degree as
the first simplicial direction. -/
def simplicialSetReplacement (X : J ⥤ SSet.{max u v w}) :
    SimplicialObject SSet.{max u v w} where
  obj := replacementSetDegree.{u,v,w} X
  map := replacementSetOperator.{u,v,w} X
  map_id n := by
    apply Sigma.hom_ext
    intro c
    simp only [replacementSetOperator, Sigma.ι_comp_desc, initialArrow_id, X.map_id, Category.id_comp,
      Category.comp_id]
    rfl
  map_comp f g := by
    apply Sigma.hom_ext
    intro c
    simp only [Category.assoc, replacementSetOperator, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc,
      initialArrow_comp, X.map_comp]
    rfl

def replacementSetMap {X Y : J ⥤ SSet.{max u v w}} (α : X ⟶ Y) :
    simplicialSetReplacement.{u,v,w} X ⟶ simplicialSetReplacement.{u,v,w} Y where
  app n := Sigma.desc fun c ↦ α.app c.left ≫ Sigma.ι (replacementSetSummand.{u,v,w} Y n) c
  naturality n m f := by
    apply Sigma.hom_ext
    intro c
    change Sigma.ι (replacementSetSummand.{u,v,w} X n) c ≫
        (replacementSetOperator.{u,v,w} X f ≫ Sigma.desc _) =
      Sigma.ι (replacementSetSummand.{u,v,w} X n) c ≫
        (Sigma.desc _ ≫ replacementSetOperator.{u,v,w} Y f)
    simp only [Category.assoc, replacementSetOperator, Sigma.ι_comp_desc_assoc,
      Sigma.ι_comp_desc, NatTrans.naturality_assoc]

def replacementSetFunctor :
    (J ⥤ SSet.{max u v w}) ⥤ SimplicialObject SSet.{max u v w} where
  obj := simplicialSetReplacement.{u,v,w}
  map := replacementSetMap.{u,v,w}
  map_id _ := by
    ext n : 1
    apply Sigma.hom_ext
    intro c
    simp [replacementSetMap, simplicialSetReplacement]
  map_comp _ _ := by
    ext n : 1
    apply Sigma.hom_ext
    intro c
    simp [replacementSetMap]

abbrev realizeDegrees : SimplicialObject SSet.{u} ⥤ SimplicialObject TopCat.{u} :=
  (Functor.whiskeringRight _ _ _).obj TopologyModelSpec.realization

/-- In the two models, stage inclusions use the string of length zero in
the same summand of the replacement. The comparison is natural in the
simplicial-set-valued diagram. -/
def realizedReplacementComparison : Prop :=
  ∀ {J : Type v} [Category.{w} J],
    ∃ e :
      ((Functor.whiskeringRight J _ _).obj TopologyModelSpec.realization) ⋙ homotopyColimit.{u,v,w} ≅
        replacementSetFunctor.{u,v,w} ⋙ realizeDegrees ⋙ realizeSimplicialSpace,
      ∀ (X : J ⥤ SSet.{max u v w}) (j : J) (x : TopologyModelSpec.realization.obj (X.obj j)),
        e.hom.app X (homotopyColimitInclusion.{u,v,w} (X ⋙ TopologyModelSpec.realization) j x) =
          realizationInclusion ((realizeDegrees.{max u v w}).obj (simplicialSetReplacement.{u,v,w} X)) ⦋0⦌
            (TopologyModelSpec.realization.{max u v w}.map
              (Sigma.ι (replacementSetSummand.{u,v,w} X (op ⦋0⦌)) (ComposableArrows.mk₀ j)) x, ⟨default⟩)

end SimplicialSetReplacement

section FirstVertex

set_option backward.isDefEq.respectTransparency false

/-- Before realization the first-vertex map sends a replacement summand to
the restriction of its label along the first-vertex simplex of the string. -/
def firstVertexSetComparison :
    replacementSetFunctor.{u,0,0} ⟶ 𝟭 (SimplicialObject SSet.{u}) where
  app B :=
    { app n := Sigma.desc (fun c : (nerve SimplexCategoryᵒᵖ).obj n ↦
        B.map (firstVertexSimplex c).op)
      naturality n m f := by
        apply Sigma.hom_ext
        intro c
        change Sigma.ι (replacementSetSummand.{u,0,0} B n) c ≫
            replacementSetOperator.{u,0,0} B f ≫ Sigma.desc _ =
          Sigma.ι (replacementSetSummand.{u,0,0} B n) c ≫ Sigma.desc _ ≫ B.map f
        simp only [Category.assoc, replacementSetOperator, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc,
          ← B.map_comp]
        exact congrArg B.map (congrArg Quiver.Hom.op (firstVertexSimplex_naturality f.unop c)) }
  naturality X Y α := by
    ext n : 1
    apply Sigma.hom_ext
    intro c
    change Sigma.ι (replacementSetSummand.{u,0,0} X n) c ≫
        (replacementSetMap.{u,0,0} α).app n ≫ Sigma.desc _ =
      Sigma.ι (replacementSetSummand.{u,0,0} X n) c ≫ Sigma.desc _ ≫ α.app n
    simp only [Category.assoc, replacementSetMap, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, NatTrans.naturality]

/-- The point-set comparison agrees with the iterated realization of the
bisimplicial first-vertex map. -/
def simplicialComparisonFactorsThroughFirstVertex : Prop :=
  ∃ e : realizeDegrees.{u} ⋙ homotopyColimit.{u,0,0} ≅
      replacementSetFunctor.{u,0,0} ⋙ realizeDegrees.{u} ⋙ realizeSimplicialSpace.{u},
    ∀ B : SimplicialObject SSet.{u},
      simplicialHomotopyColimitComparison (B ⋙ TopologyModelSpec.realization) =
        e.hom.app B ≫ realizeSimplicialSpace.map (realizeDegrees.map (firstVertexSetComparison.app B))

end FirstVertex

section SimplexResolution

set_option backward.isDefEq.respectTransparency false

/-- For a string restricted along a simplex operator, the arrow from the
last retained vertex to the original last vertex. -/
def lastArrow {C : Type u} [Category.{v} C] {m n : SimplexCategoryᵒᵖ}
    (f : n ⟶ m) (c : (nerve C).obj n) :
    ((nerve C).map f c).right ⟶ c.right :=
  c.map (homOfLE (Fin.le_last (f.unop.toOrderHom (Fin.last m.unop.len))))

theorem lastArrow_id {C : Type u} [Category.{v} C] {n : SimplexCategoryᵒᵖ}
    (c : (nerve C).obj n) : lastArrow (𝟙 n) c = 𝟙 c.right :=
  c.map_id _

theorem lastArrow_comp {C : Type u} [Category.{v} C] {l m n : SimplexCategoryᵒᵖ}
    (f : n ⟶ m) (g : m ⟶ l) (c : (nerve C).obj n) :
    lastArrow (f ≫ g) c = lastArrow g ((nerve C).map f c) ≫ lastArrow f c :=
  c.map_comp _ _

abbrev simplexResolutionSummand (X : SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (c : (nerve X.Elements).obj n) : SSet.{u} :=
  SSet.stdSimplex.obj c.right.obj.unop

def simplexResolutionOperator (X : SSet.{u}) {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    (∐ simplexResolutionSummand X n) ⟶ ∐ simplexResolutionSummand X m :=
  Sigma.desc fun c ↦ SSet.stdSimplex.map (lastArrow f c).hom.unop ≫
    Sigma.ι (simplexResolutionSummand X m) ((nerve X.Elements).map f c)

/-- A bisimplex of the resolution is a string in the category of elements
and a simplex of the representable at its last vertex. -/
def simplexResolution (X : SSet.{u}) : SimplicialObject SSet.{u} where
  obj n := ∐ simplexResolutionSummand X n
  map := simplexResolutionOperator X
  map_id n := by
    apply Sigma.hom_ext
    intro c
    simp only [simplexResolutionOperator, Sigma.ι_comp_desc, lastArrow_id]
    change SSet.stdSimplex.map (𝟙 c.right.obj.unop) ≫ Sigma.ι (simplexResolutionSummand X n) c =
      Sigma.ι (simplexResolutionSummand X n) c ≫ 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  map_comp f g := by
    apply Sigma.hom_ext
    intro c
    simp only [Category.assoc, simplexResolutionOperator, Sigma.ι_comp_desc,
      Sigma.ι_comp_desc_assoc, lastArrow_comp]
    rw [← Category.assoc, ← Functor.map_comp]
    rfl

/-- In the horizontal direction, forget the simplex of the representable. -/
def simplexResolutionForget (X : SSet.{u}) :
    simplexResolution X ⟶ nerve X.Elements ⋙ Functor.const SimplexCategoryᵒᵖ where
  app n := Sigma.desc fun c ↦ { app := fun _ ↦ ↾fun _ ↦ c }
  naturality n m f := by
    apply Sigma.hom_ext
    intro c
    change Sigma.ι (simplexResolutionSummand X n) c ≫
        simplexResolutionOperator X f ≫ Sigma.desc _ =
      Sigma.ι (simplexResolutionSummand X n) c ≫ Sigma.desc _ ≫ _
    simp only [Category.assoc, simplexResolutionOperator, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
    rfl

/-- In the vertical direction, evaluate the represented simplex in the
original simplicial set. -/
def simplexResolutionAugmentation (X : SSet.{u}) :
    simplexResolution X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj X where
  app n := Sigma.desc fun c ↦ SSet.yonedaEquiv.symm c.right.val
  naturality n m f := by
    apply Sigma.hom_ext
    intro c
    change Sigma.ι (simplexResolutionSummand X n) c ≫
        simplexResolutionOperator X f ≫ Sigma.desc _ =
      Sigma.ι (simplexResolutionSummand X n) c ≫ Sigma.desc _ ≫ 𝟙 X
    simp only [Category.assoc, simplexResolutionOperator, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc,
      Category.comp_id]
    exact (SSet.yonedaEquiv_symm_naturality_left (lastArrow f c).hom.unop _).trans
      (congrArg SSet.yonedaEquiv.symm (lastArrow f c).map_val)

/-- The forgetful projection of the simplex resolution is a homotopy
equivalence upon realizing the vertical direction at each horizontal degree. -/
def simplexResolutionForgetOnRealizedDegrees : Prop :=
  ∀ (X : SSet.{u}) (n : SimplexCategoryᵒᵖ),
    ∃ e : ContinuousMap.HomotopyEquiv
        (TopologyModelSpec.realization.obj ((simplexResolution X).obj n))
        (TopologyModelSpec.realization.obj ((nerve X.Elements ⋙ Functor.const SimplexCategoryᵒᵖ).obj n)),
      e.toFun = (TopologyModelSpec.realization.map ((simplexResolutionForget X).app n)).hom

/-- Objects in this index have a simplex and an arrow from its degree to
the chosen degree in the opposite simplex category. The augmentation
evaluates the simplex along this arrow. -/
abbrev simplexResolutionIndex (X : SSet.{u}) (k : SimplexCategoryᵒᵖ) :=
  CostructuredArrow (Functor.Elements.π X) k

def simplexResolutionIndexValue {X : SSet.{u}} {k : SimplexCategoryᵒᵖ}
    (a : simplexResolutionIndex X k) : X.obj k :=
  X.map a.hom a.left.val

abbrev simplexResolutionIndexFiber (X : SSet.{u}) {k : SimplexCategoryᵒᵖ} (x : X.obj k) :=
  ObjectProperty.FullSubcategory
    (fun a : simplexResolutionIndex X k ↦ simplexResolutionIndexValue a = x)

def simplexResolutionFiberTerminal : Prop :=
  ∀ (X : SSet.{u}) (k : SimplexCategoryᵒᵖ) (x : X.obj k),
    ∃ a : simplexResolutionIndexFiber X x, Nonempty (IsTerminal a)

/-- The classifying space of the simplex resolution's fiber over any fixed
vertical simplex is contractible. -/
def simplexResolutionFiberContractible : Prop :=
  ∀ (X : SSet.{u}) (k : SimplexCategoryᵒᵖ) (x : X.obj k),
    ContractibleSpace (TopologyModelSpec.realization.obj (nerve (simplexResolutionIndexFiber X x)))

/-- For a fixed vertical degree, the simplicial resolution is the nerve
of the corresponding costructured-arrow category. -/
def simplexResolutionSliceComparison : Prop :=
  ∀ (X : SSet.{u}) (k : SimplexCategoryᵒᵖ),
    ∃ e : nerve (simplexResolutionIndex X k) ≅ (simplexResolution X).flip.obj k,
      ∀ (n : SimplexCategoryᵒᵖ) (c : (nerve (simplexResolutionIndex X k)).obj n),
        e.hom.app n c =
          (Sigma.ι (simplexResolutionSummand X n)
              (c ⋙ CostructuredArrow.proj (Functor.Elements.π X) k)).app k
            (SSet.stdSimplex.objEquiv.symm c.right.hom.unop)

/-- Under the nerve description, the augmentation transports the label
at the last vertex along its arrow into the chosen degree. -/
def simplexResolutionSliceAugmentation : Prop :=
  ∀ (X : SSet.{u}) (k n : SimplexCategoryᵒᵖ)
    (c : (nerve (simplexResolutionIndex X k)).obj n),
    let b := c ⋙ CostructuredArrow.proj (Functor.Elements.π X) k
    ((simplexResolutionAugmentation X).app n).app k
        ((Sigma.ι (simplexResolutionSummand X n) b).app k
          (SSet.stdSimplex.objEquiv.symm c.right.hom.unop)) =
      simplexResolutionIndexValue c.right

/-- The augmentation is a homotopy equivalence upon realizing the horizontal
direction at each fixed vertical degree. -/
def simplexResolutionAugmentationOnRealizedDegrees : Prop :=
  ∀ (X : SSet.{u}) (k : SimplexCategoryᵒᵖ),
    ∃ e : ContinuousMap.HomotopyEquiv
        (TopologyModelSpec.realization.obj ((simplexResolution X).flip.obj k))
        (TopologyModelSpec.realization.obj ((Functor.const SimplexCategoryᵒᵖ).obj (X.obj k))),
      e.toFun = (TopologyModelSpec.realization.map
        (((flipFunctor SimplexCategoryᵒᵖ SimplexCategoryᵒᵖ (Type u)).map
          (simplexResolutionAugmentation X)).app k)).hom

/-- The edge from the first to the last object of a simplex string. -/
def resolutionCrossArrow {X : SSet.{u}} {n : SimplexCategory}
    (c : (nerve X.Elements).obj (op n)) : c.left ⟶ c.right :=
  c.map (homOfLE (Fin.zero_le (Fin.last n.len)))

/-- The inclusion of the topological simplex labelled by a string at a fixed
horizontal degree. -/
def resolutionEntry (X : SSet.{u}) {n : SimplexCategory} (c : (nerve X.Elements).obj (op n))
    (q : SimplexCategory.toTop.{u}.obj c.right.obj.unop) :
    (realizeDegrees.obj (simplexResolution X)).obj (op n) :=
  TopologyModelSpec.realization.map (Sigma.ι (simplexResolutionSummand X (op n)) c)
    (SSet.toTopSimplex.inv.app c.right.obj.unop q)

def resolutionChart (X : SSet.{u}) {n : SimplexCategory} (c : (nerve X.Elements).obj (op n))
    (p : SimplexCategory.toTop.{u}.obj n) (q : SimplexCategory.toTop.{u}.obj c.right.obj.unop) :
    realizeSimplicialSpace.obj (realizeDegrees.obj (simplexResolution X)) :=
  realizationInclusion (realizeDegrees.obj (simplexResolution X)) n (resolutionEntry X c q, p)

/-- On the resolution, the first-vertex map of the string and evaluation
of its represented simplex are continuously homotopic. -/
def simplexResolutionInterpolation : Prop :=
  ∀ (X : SSet.{u}),
    ∃ H : C(unitInterval × realizeSimplicialSpace.obj (realizeDegrees.obj (simplexResolution X)),
        TopologyModelSpec.realization.obj X),
      ∀ (n : SimplexCategory) (c : (nerve X.Elements).obj (op n))
        (p : SimplexCategory.toTop.{u}.obj n) (q : SimplexCategory.toTop.{u}.obj c.right.obj.unop),
        H (0, resolutionChart X c p q) = TopologyModelSpec.simplexMap c.left.val
          (SimplexCategory.toTop.map (firstVertexSimplex (c ⋙ Functor.Elements.π X)) p) ∧
        H (1, resolutionChart X c p q) = TopologyModelSpec.simplexMap c.right.val q

/-- In each fixed label degree, the simplicial replacement is the nerve of
the category of elements of that slice. Its comparison restricts each
initial label along the first-vertex simplex. -/
def firstVertexSetComparisonOnSlices : Prop :=
  ∀ (B : SimplicialObject SSet.{u}) (k : SimplexCategoryᵒᵖ),
    let F := B.flip.obj k
    ∃ e : nerve F.Elements ≅ (simplicialSetReplacement.{u,0,0} B).flip.obj k,
      (∀ (n : SimplexCategoryᵒᵖ) (c : (nerve F.Elements).obj n),
        e.hom.app n c =
          (Sigma.ι (replacementSetSummand.{u,0,0} B n) (c ⋙ Functor.Elements.π F)).app k c.left.val) ∧
      ∀ (n : SimplexCategoryᵒᵖ) (c : (nerve F.Elements).obj n),
        ((firstVertexSetComparison.app B).app n).app k (e.hom.app n c) =
          F.map (firstVertexSimplex (c ⋙ Functor.Elements.π F)).op c.left.val

end SimplexResolution

section IteratedRealization

/-- A point represented by one bisimplex and its two sets of barycentric
coordinates in the iterated realization. -/
def iteratedRealizationChart (B : SimplicialObject SSet.{u}) {m n : SimplexCategory}
    (a : (B.obj (op m)).obj (op n)) (p : SimplexCategory.toTop.{u}.obj m)
    (q : SimplexCategory.toTop.{u}.obj n) :
    realizeSimplicialSpace.obj (realizeDegrees.obj B) :=
  realizationInclusion (realizeDegrees.obj B) m (TopologyModelSpec.simplexMap a q, p)

/-- Interchanging the realization directions exchanges the barycentric
coordinates of each bisimplex and is natural in the bisimplicial set. -/
def iteratedRealizationInterchange : Prop :=
  ∃ e : (flipFunctor SimplexCategoryᵒᵖ SimplexCategoryᵒᵖ (Type u)) ⋙
          (realizeDegrees ⋙ realizeSimplicialSpace) ≅ realizeDegrees ⋙ realizeSimplicialSpace,
    ∀ (B : SimplicialObject SSet.{u}) (m n : SimplexCategory)
      (a : (B.obj (op m)).obj (op n)) (p : SimplexCategory.toTop.{u}.obj m)
      (q : SimplexCategory.toTop.{u}.obj n),
      e.inv.app B (iteratedRealizationChart B a p q) =
        iteratedRealizationChart B.flip a q p

/-- The realizations in the curried and uncurried presentations have the same
characteristic maps on the products of the two simplices. -/
def iteratedRealizationModelComparison : Prop :=
  ∃ e : (realizeDegrees ⋙ realizeSimplicialSpace) ≅
      Functor.uncurry ⋙ TopologyBisimplicialSpec.iteratedRealization.{u},
    ∀ (B : SimplicialObject SSet.{u}) (m n : SimplexCategory)
      (a : (B.obj (op m)).obj (op n)) (p : SimplexCategory.toTop.{u}.obj m)
      (q : SimplexCategory.toTop.{u}.obj n),
      e.hom.app B (iteratedRealizationChart B a p q) =
        TopologyBisimplicialSpec.iteratedChart (Functor.uncurry.obj B) m
          (TopologyModelSpec.simplexMap
            (X := (TopologyBisimplicialSpec.rows.obj (Functor.uncurry.obj B)).obj (op m)) a q, p)

end IteratedRealization

section Latching

/-- Proper degeneracy operators into horizontal degree `n`. Here the
opposite of each indexing arrow is a proper simplex surjection. -/
abbrev DegeneracyIndex (n : ℕ) :=
  ObjectProperty.FullSubcategory
    (fun a : Over (op ⦋n⦌) ↦ Epi a.hom.unop ∧ a.left.unop.len < n)

abbrev degeneracyIndexDegree (n : ℕ) : DegeneracyIndex n ⥤ SimplexCategoryᵒᵖ :=
  ObjectProperty.ι _ ⋙ Over.forget _

/-- The horizontal degenerate simplices in degree `n`, as a vertical
subcomplex. Vertical operators preserve horizontal degeneracy. -/
def horizontalDegeneracies (B : SimplicialObject SSet.{u}) (n : ℕ) :
    (B.obj (op ⦋n⦌)).Subcomplex where
  obj k := SSet.degenerate (B.flip.obj k) n
  map f _ ha := SSet.degenerate_app_apply ha (B.flip.map f)

def degeneracyCocone (B : SimplicialObject SSet.{u}) (n : ℕ) :
    Cocone (degeneracyIndexDegree n ⋙ B) where
  pt := horizontalDegeneracies B n
  ι :=
    { app j := Subfunctor.lift (B.map j.obj.hom) (by
        intro k x hx
        obtain ⟨y, rfl⟩ := hx
        exact ⟨j.obj.left.unop.len, j.property.2, j.obj.hom.unop, y, rfl⟩)
      naturality := by
        intro j k f
        ext l : 2
        apply DFunLike.ext
        intro x
        apply Subtype.ext
        change (B.map k.obj.hom).app l ((B.map f.hom.left).app l x) =
          (B.map j.obj.hom).app l x
        exact congrArg (fun t : B.obj j.obj.left ⟶ B.obj (op ⦋n⦌) ↦ t.app l x)
          ((B.map_comp f.hom.left k.obj.hom).symm.trans
            (congrArg B.map (Over.w f.hom))) }

def horizontalDegeneracyColimit : Prop :=
  ∀ (B : SimplicialObject SSet.{u}) (n : ℕ), Nonempty (IsColimit (degeneracyCocone B n))

/-- The latching map of the degreewise realization is the realization of
the vertical subcomplex inclusion. -/
def realizedHorizontalDegeneracyColimit : Prop :=
  ∀ (B : SimplicialObject SSet.{u}) (n : ℕ),
    Nonempty (IsColimit (TopologyModelSpec.realization.mapCocone (degeneracyCocone B n))) ∧
      Mono (horizontalDegeneracies B n).ι

end Latching

/-- The comparison on representables uses the same first-vertex map as the
comparison on arbitrary simplicial spaces. -/
def simplicialComparisonOnRepresentables : Prop :=
  ∀ n : SimplexCategory,
    let X := discreteSimplicialSpace (SSet.stdSimplex.{u}.obj n)
    ∃ e : ContinuousMap.HomotopyEquiv (homotopyColimit.{u,0,0}.obj X)
        (realizeSimplicialSpace.obj X),
      e.toFun = (simplicialHomotopyColimitComparison X).hom

section DefinitionTypes

set_option linter.checkUnivs false

def replacementDegreeType := type_of% (@replacementDegree.{u,v,w})
def replacementDegreeValue := @replacementDegree.{u,v,w}
def replacementOperatorType := type_of% (@replacementOperator.{u,v,w})
def replacementOperatorValue := @replacementOperator.{u,v,w}
def simplicialReplacementType := type_of% (@simplicialReplacement.{u,v,w})
def simplicialReplacementValue := @simplicialReplacement.{u,v,w}
def replacementFunctorType := type_of% (@replacementFunctor.{u,v,w})
def replacementFunctorValue := @replacementFunctor.{u,v,w}
def realizeSimplicialSpaceType := type_of% (@realizeSimplicialSpace)
def realizationInclusionType := type_of% (@realizationInclusion)
def homotopyColimitType := type_of% (@homotopyColimit.{u,v,w})
def homotopyColimitValue := @homotopyColimit.{u,v,w}
def homotopyColimitInclusionType := type_of% (@homotopyColimitInclusion.{u,v,w})
def homotopyColimitInclusionValue := @homotopyColimitInclusion.{u,v,w}
def homotopyColimitFiberMapType := type_of% (@homotopyColimitFiberMap.{u,v,w})
def homotopyColimitFiberMapValue := @homotopyColimitFiberMap.{u,v,w}
def simplicialHomotopyColimitComparisonType := type_of% (@simplicialHomotopyColimitComparison)
def IsLeftFibrationType := type_of% (@IsLeftFibration)
def CoherentSpaceDiagramType := type_of% (@CoherentSpaceDiagram)
def groupoidCompletionType := type_of% (@groupoidCompletion)
def coherentHomotopyColimitType := type_of% (@coherentHomotopyColimit)
def coherentStageType := type_of% (@coherentStage)
def coherentStageMapType := type_of% (@coherentStageMap)
def coherentHomotopyColimitInclusionType := type_of% (@coherentHomotopyColimitInclusion)
def coherentHomotopyColimitFiberMapType := type_of% (@coherentHomotopyColimitFiberMap)
def realizedStageInclusionType := type_of% (@realizedStageInclusion)
def realizedStageFiberMapType := type_of% (@realizedStageFiberMap)
def comparisonOnFiberType := type_of% (@comparisonOnFiber)
def simplicialSetReplacementType := type_of% (@simplicialSetReplacement.{u,v,w})
def simplicialSetReplacementValue := @simplicialSetReplacement.{u,v,w}
def replacementSetFunctorType := type_of% (@replacementSetFunctor.{u,v,w})
def replacementSetFunctorValue := @replacementSetFunctor.{u,v,w}
def discreteSimplicialSpaceType := type_of% (@discreteSimplicialSpace)

end DefinitionTypes

end KTheoryFoundations.HomotopyColimitSpec
