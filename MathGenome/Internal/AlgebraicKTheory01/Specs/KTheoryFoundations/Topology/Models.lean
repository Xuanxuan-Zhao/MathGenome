import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.Whitehead
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.RelativeSingularChains

/-! Common models for the realizations, based spaces and homology used in higher K-theory. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial unitInterval Topology

universe u v w
namespace KTheoryFoundations.TopologyModelSpec

abbrev realization : SSet.{u} ⥤ TopCat.{u} := SSet.toTop

/-- The characteristic map of the simplex represented by (a). -/
def simplexMap {X : SSet.{u}} {n : SimplexCategory} (a : X.obj (op n)) :
    SimplexCategory.toTop.obj n ⟶ realization.obj X :=
  SSet.toTopSimplex.inv.app n ≫ realization.map (SSet.yonedaEquiv.symm a)

/-- Diagram of simplices of (X), indexed by copies of simplices labelled by their elements. -/
def simplexDiagram (X : SSet.{u}) : X.Elementsᵒᵖ ⥤ TopCat.{u} :=
  (Functor.Elements.π X).leftOp ⋙ SimplexCategory.toTop

/-- The coend quotient. Its underlying type is the quotient of
`Σ j : X.Elementsᵒᵖ, (simplexDiagram X).obj j` by the identifications
`(X(α)(a), t) ~ (a, α(t))` for every simplex operator `α`. The topology is
final for the maps from the individual topological simplices. -/
def realizationQuotient (X : SSet.{u}) : Cocone (simplexDiagram X) :=
  TopCat.coconeOfCoconeForget
    (Types.TypeMax.colimitCocone (simplexDiagram X ⋙ forget TopCat))

def quotientComparison : Prop :=
  ∀ (X : SSet.{u}), ∃ e : (realizationQuotient X).pt ≅ realization.obj X,
    ∀ j : X.Elementsᵒᵖ, (realizationQuotient X).ι.app j ≫ e.hom = simplexMap j.unop.2

def simplexOperators : Prop :=
  ∀ {X : SSet.{u}} {m n : SimplexCategory} (α : m ⟶ n) (a : X.obj (op n)),
    SimplexCategory.toTop.map α ≫ simplexMap a = simplexMap (X.map α.op a)

def simplexMapNaturality : Prop :=
  ∀ {X Y : SSet.{u}} (f : X ⟶ Y) {n : SimplexCategory} (a : X.obj (op n)),
    simplexMap a ≫ realization.map f = simplexMap (f.app _ a)

/-- Realization of the nerve, with its functorial action on classifying spaces. -/
abbrev classifyingSpace : Cat.{v,u} ⥤ TopCat.{max u v} :=
  CategoryTheory.nerveFunctor ⋙ realization

def vertex {X : SSet.{u}} (a : X _⦋0⦌) : realization.obj X :=
  realization.map (SSet.yonedaEquiv.symm a) default

def edgePathMap {X : SSet.{u}} {a b : X _⦋0⦌} (e : X.Edge a b) :
    TopCat.I.{u} ⟶ realization.obj X :=
  SSet.stdSimplex.toTopObjIsoI.inv ≫ realization.map (SSet.yonedaEquiv.symm e.edge)

def vertexNaturality : Prop :=
  ∀ {X Y : SSet.{u}} (f : X ⟶ Y) (a : X _⦋0⦌),
    realization.map f (vertex a) = vertex (f.app _ a)

def edgeEndpoints : Prop :=
  ∀ {X : SSet.{u}} {a b : X _⦋0⦌} (e : X.Edge a b),
    edgePathMap e (ULift.up 0) = vertex a ∧ edgePathMap e (ULift.up 1) = vertex b

def classifyingVertex {D : Type u} [Category.{v} D] (d : D) :
    classifyingSpace.obj (Cat.of D) :=
  vertex (CategoryTheory.nerveEquiv.symm d)

abbrev BisimplicialSet := (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) ⥤ Type u

def bisimplicialDiagonal : BisimplicialSet.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringLeft _ _ _).obj (Functor.diag _)

abbrev bisimplicialRealization : BisimplicialSet.{u} ⥤ TopCat.{u} :=
  bisimplicialDiagonal ⋙ realization

/-- The compactly generated topology on the same carrier as `X`. -/
def kification (X : TopCat.{u}) : TopCat.{u} :=
  @TopCat.of X (TopologicalSpace.compactlyGenerated.{u} X)

abbrev compactlyGeneratedProduct (X Y : TopCat.{u}) : TopCat.{u} :=
  kification (TopCat.of (X × Y))

abbrev compactlyGeneratedMappingSpace (X Y : TopCat.{u}) : TopCat.{u} :=
  kification (TopCat.of C(X, Y))

def compactlyGeneratedRealization : Prop :=
  ∀ (X : SSet.{u}), CompactlyGeneratedSpace (realization.obj X)

def compactlyGeneratedKification : Prop :=
  ∀ (X : TopCat.{u}), CompactlyGeneratedSpace (kification X)

def kificationContinuity : Prop :=
  ∀ (X Y : TopCat.{u}) [CompactlyGeneratedSpace X] (f : X → Y),
    Continuous[X.str, (kification Y).str] f ↔ Continuous[X.str, Y.str] f

def compactlyGeneratedProductContinuity : Prop :=
  ∀ (Z X Y : TopCat.{u}) [CompactlyGeneratedSpace Z] (f : Z → X × Y),
    Continuous[Z.str, (compactlyGeneratedProduct X Y).str] f ↔
      Continuous (Prod.fst ∘ f) ∧ Continuous (Prod.snd ∘ f)

def compactlyGeneratedEvaluation : Prop :=
  ∀ X Y : TopCat.{u},
    Continuous[(compactlyGeneratedProduct X (compactlyGeneratedMappingSpace X Y)).str, Y.str]
      (fun p : X × C(X, Y) ↦ p.2 p.1)

section Paths

variable {X : Type u} {Y : Type v} {X' : Type w} {Y' : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']

abbrev BasedMap (x : X) (y : Y) := P202Specs.Topology.PointedMap X Y x y

abbrev BasedHomotopyEquiv (x : X) (y : Y) :=
  P202Specs.Topology.PointedHomotopyEquivalence X Y x y

abbrev Loops (x : X) := LoopSpace X x

abbrev loopBasepoint (x : X) : Loops x := Path.refl x

/-- Postcomposition on endpoint-fixed paths, using the compact-open topology. -/
def loopMap {x : X} {y : Y} (f : BasedMap x y) :
    BasedMap (loopBasepoint x) (loopBasepoint y) where
  map :=
    { toFun := fun p ↦ ⟨f.map.comp p.toContinuousMap,
        (congrArg f.map p.source).trans f.point, (congrArg f.map p.target).trans f.point⟩
      continuous_toFun := continuous_induced_rng.mpr
        ((ContinuousMap.continuous_postcomp f.map).comp continuous_induced_dom) }
  point := by ext t; exact f.point

/-- The path homotopy fiber over `y`, with the subspace topology from the
product with the compact-open path mapping space. The initial endpoint varies
with the point of the source. -/
def HomotopyFiber (f : C(X, Y)) (y : Y) :=
  {p : X × C(I, Y) // p.2 0 = f p.1 ∧ p.2 1 = y}

instance (f : C(X, Y)) (y : Y) : TopologicalSpace (HomotopyFiber f y) :=
  inferInstanceAs (TopologicalSpace {p : X × C(I, Y) // p.2 0 = f p.1 ∧ p.2 1 = y})

def fiberPath {f : C(X, Y)} {y : Y} (p : HomotopyFiber f y) :
    Path (f p.val.1) y :=
  ⟨p.val.2, p.property.1, p.property.2⟩

def fiberEquiv (f : C(X, Y)) (y : Y) : HomotopyFiber f y ≃ (Σ x : X, Path (f x) y) where
  toFun p := ⟨p.val.1, fiberPath p⟩
  invFun p := ⟨(p.1, p.2.toContinuousMap), p.2.source, p.2.target⟩
  left_inv := by rintro ⟨⟨x, γ⟩, h⟩; rfl
  right_inv := by rintro ⟨x, γ⟩; rfl

def fiberProjection (f : C(X, Y)) (y : Y) : C(HomotopyFiber f y, X) :=
  ⟨fun p ↦ p.val.1, continuous_fst.comp continuous_subtype_val⟩

def fiberBasepoint {x : X} {y : Y} (f : BasedMap x y) : HomotopyFiber f.map y :=
  ⟨(x, ContinuousMap.const I y), f.point.symm, rfl⟩

def loopsToFiber {x : X} {y : Y} (f : BasedMap x y) :
    BasedMap (loopBasepoint y) (fiberBasepoint f) where
  map := ⟨fun p ↦ ⟨(x, p.toContinuousMap), p.source.trans f.point.symm, p.target⟩,
    (continuous_const.prodMk continuous_induced_dom).subtype_mk _⟩
  point := rfl

/-- The induced map of path fibers of a strictly commuting square. -/
def fiberMap {f : C(X, Y)} {g : C(X', Y')} (a : C(X, X')) (b : C(Y, Y'))
    (h : b.comp f = g.comp a) (y : Y) : C(HomotopyFiber f y, HomotopyFiber g (b y)) :=
  ⟨fun p ↦ ⟨(a p.val.1, b.comp p.val.2),
      (congrArg b p.property.1).trans (DFunLike.congr_fun h p.val.1),
      congrArg b p.property.2⟩,
    ((a.continuous.comp continuous_fst).prodMk
       ((ContinuousMap.continuous_postcomp b).comp continuous_snd)).comp
       continuous_subtype_val |>.subtype_mk _⟩

abbrev PiZero (X : Type u) [TopologicalSpace X] := ZerothHomotopy X

abbrev piZeroMap (f : C(X, Y)) : PiZero X → PiZero Y := P202Specs.Topology.componentMap f

/-- The homotopy group in degree `n + 1`, with the later path on the left
in the multiplication convention of the realized nerve. -/
abbrev PiSucc (n : ℕ) (x : X) := HomotopyGroup.Pi (n + 1) X x

abbrev piSuccMap (n : ℕ) {x : X} {y : Y} (f : BasedMap x y) :
    PiSucc n x →* PiSucc n y := P202Specs.Topology.rawHigherMap n f

abbrev piOneIso (x : X) : PiSucc 0 x ≃* FundamentalGroup X x :=
  HomotopyGroup.pi1MulEquivFundamentalGroup

abbrev IsWeakEquivalence (f : C(X, Y)) : Prop :=
  Function.Bijective (piZeroMap f) ∧
    ∀ (n : ℕ) (x : X), Function.Bijective (piSuccMap n (⟨f, rfl⟩ : BasedMap x (f x)))

def whiteheadCompatibility : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)),
    IsWeakEquivalence f ↔ P202Specs.Topology.IsWeakHomotopyEquivalence f

end Paths

abbrev SpacePair := P202Specs.RelativeSingularChains.Pair.{u}

abbrev integralChains : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℤ) ℤ :=
  P202Specs.SingularChains.ordinaryFunctor ℤ ℤ

abbrev integralHomology (n : ℤ) : TopCat.{u} ⥤ ModuleCat.{u} ℤ :=
  P202Specs.SingularChains.homologyFunctor ℤ ℤ n

abbrev relativeIntegralChains : SpacePair.{u} ⥤ ChainComplex (ModuleCat.{u} ℤ) ℤ :=
  P202Specs.RelativeSingularChains.relativeFunctor integralChains

abbrev relativeIntegralHomology (n : ℤ) : SpacePair.{u} ⥤ ModuleCat.{u} ℤ :=
  P202Specs.RelativeSingularChains.relativeHomologyFunctor ℤ ℤ n

/-- Apply the normalized Moore complex to the degreewise free abelian group
on a simplicial set. -/
abbrev normalizedIntegralChains : SSet.{u} ⥤ ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (SimplicialObject.whiskering _ _).obj (P202Specs.SingularChains.finsuppFunctor ℤ ℤ) ⋙
    AlgebraicTopology.normalizedMooreComplex _

abbrev normalizedIntegralHomology (n : ℕ) : SSet.{u} ⥤ ModuleCat.{u} ℤ :=
  normalizedIntegralChains ⋙ HomologicalComplex.homologyFunctor _ _ n

def normalizedSingularComparison : Prop :=
  ∀ (n : ℕ), Nonempty
    (integralHomology.{u} (n : ℤ) ≅ TopCat.toSSet ⋙ normalizedIntegralHomology n)

abbrev normalizedSingularChains : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℤ) ℤ :=
  TopCat.toSSet ⋙ normalizedIntegralChains ⋙ (P202Specs.SingularChains.degreeEmbedding 0).extendFunctor _

abbrev relativeNormalizedIntegralChains : SpacePair.{u} ⥤ ChainComplex (ModuleCat.{u} ℤ) ℤ :=
  P202Specs.RelativeSingularChains.relativeFunctor normalizedSingularChains

abbrev relativeNormalizedIntegralHomology (n : ℤ) : SpacePair.{u} ⥤ ModuleCat.{u} ℤ :=
  relativeNormalizedIntegralChains ⋙ HomologicalComplex.homologyFunctor _ _ n

def normalizedRelativeComparison : Prop :=
  ∀ n : ℤ, Nonempty (relativeNormalizedIntegralHomology.{u} n ≅ relativeIntegralHomology n)

/-- The edge attached to an arrow follows that arrow from source to target. -/
def classifyingEdgeFormula : Prop :=
  ∀ {D : Type u} [Category.{v} D] {d e : D} (f : d ⟶ e),
    ∃ p : Path (classifyingVertex d) (classifyingVertex e), ∀ t : I,
      p t = edgePathMap (CategoryTheory.nerve.edgeMk f) (ULift.up t)

/-! Types of the canonical values used by the definition bindings. -/

section DefinitionTypes

-- Independent input universes are combined by max in several of these types.
set_option linter.checkUnivs false

def realizationType := type_of% (@realization)
def simplexMapType := type_of% (@simplexMap)
def simplexDiagramType := type_of% (@simplexDiagram)
def realizationQuotientType := type_of% (@realizationQuotient)
def classifyingSpaceType := type_of% (@classifyingSpace)
def vertexType := type_of% (@vertex)
def edgePathMapType := type_of% (@edgePathMap)
def classifyingVertexType := type_of% (@classifyingVertex)
def BisimplicialSetType := type_of% (@BisimplicialSet)
def bisimplicialDiagonalType := type_of% (@bisimplicialDiagonal)
def bisimplicialRealizationType := type_of% (@bisimplicialRealization)
def kificationType := type_of% (@kification)
def compactlyGeneratedProductType := type_of% (@compactlyGeneratedProduct)
def compactlyGeneratedMappingSpaceType := type_of% (@compactlyGeneratedMappingSpace)
def BasedMapType := type_of% (@BasedMap)
def BasedHomotopyEquivType := type_of% (@BasedHomotopyEquiv)
def LoopsType := type_of% (@Loops)
def loopBasepointType := type_of% (@loopBasepoint)
def loopMapType := type_of% (@loopMap)
def HomotopyFiberType := type_of% (@HomotopyFiber)
def fiberPathType := type_of% (@fiberPath)
def fiberEquivType := type_of% (@fiberEquiv)
def fiberProjectionType := type_of% (@fiberProjection)
def fiberBasepointType := type_of% (@fiberBasepoint)
def loopsToFiberType := type_of% (@loopsToFiber)
def fiberMapType := type_of% (@fiberMap)
def PiZeroType := type_of% (@PiZero)
def piZeroMapType := type_of% (@piZeroMap)
def PiSuccType := type_of% (@PiSucc)
def piSuccMapType := type_of% (@piSuccMap)
def piOneIsoType := type_of% (@piOneIso)
def IsWeakEquivalenceType := type_of% (@IsWeakEquivalence)
def SpacePairType := type_of% (@SpacePair)
def integralChainsType := type_of% (@integralChains)
def integralHomologyType := type_of% (@integralHomology)
def relativeIntegralChainsType := type_of% (@relativeIntegralChains)
def relativeIntegralHomologyType := type_of% (@relativeIntegralHomology)
def normalizedIntegralChainsType := type_of% (@normalizedIntegralChains)
def normalizedIntegralHomologyType := type_of% (@normalizedIntegralHomology)
def normalizedSingularChainsType := type_of% (@normalizedSingularChains)
def relativeNormalizedIntegralChainsType := type_of% (@relativeNormalizedIntegralChains)
def relativeNormalizedIntegralHomologyType := type_of% (@relativeNormalizedIntegralHomology)

end DefinitionTypes

end KTheoryFoundations.TopologyModelSpec
