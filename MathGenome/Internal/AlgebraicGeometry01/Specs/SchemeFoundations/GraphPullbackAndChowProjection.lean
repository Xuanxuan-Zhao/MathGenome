import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowProjectionForFlatProperMaps
import Mathlib.AlgebraicGeometry.Morphisms.Separated

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped BigOperators

universe u

namespace Specs.SchemeFoundations.GraphPullbackAndChowProjection

open _root_.SchemeFoundations.ChowCycleSpecs
open _root_.SchemeFoundations.Specs.ProperPushforwardOnChow (LiftsProperPush)
open ChowIntersectionRing FlatPullbackOfChowProducts
open ChowProjectionForFlatProperMaps (dimensionProduct)
open ChowFirstChernAction (cycleClass)
open ClassicalProjectiveMorphisms (ClassicallyProjective)

noncomputable section

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}

/-- A choice of intersection ring on an integral smooth projective variety. -/
structure ChowVariety (p : X ⟶ Spec (.of k)) where
  integral : IsIntegral X
  noetherian : IsNoetherian X
  smooth : Smooth p
  projective : ClassicallyProjective p
  dim : ℕ
  dimension : topologicalKrullDim X = (dim : WithBot ℕ∞)
  ring : letI := noetherian; DirectSum.GCommRing (GradedChow X dim)
  isIntersectionRing :
    letI := integral
    letI := noetherian
    IsIntersectionRing dim dimension ring

variable {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)} {s : Z ⟶ Spec (.of k)}

abbrev ChowVariety.chow (A : ChowVariety p) (r : ℤ) := @Chow X A.noetherian r

abbrev ChowVariety.graded (A : ChowVariety p) (j : ℤ) := A.chow ((A.dim : ℤ) - j)

/-- The prescribed Chow operations for a pure-dimensional flat map. -/
structure FlatChow (A : ChowVariety p) (B : ChowVariety q) (f : X ⟶ Y) [Flat f] where
  relDim : ℕ
  dim_eq : B.dim + relDim = A.dim
  pure : PureRelativeDimension f relDim
  pull : ∀ j, B.graded j →+ A.graded j
  lifts :
    letI := A.noetherian
    letI := B.noetherian
    IsGradedFlatPull f dim_eq pure pull

/-- Proper pushforward with its prescribed action on cycles. -/
structure ProperChow (A : ChowVariety p) (B : ChowVariety q) (f : X ⟶ Y)
    [IsProper f] where
  push : ∀ r, A.chow r →+ B.chow r
  lifts :
    letI := A.noetherian
    letI := B.noetherian
    ∀ r, LiftsProperPush f r (push r)

abbrev fst : pullback p q ⟶ X := pullback.fst p q
abbrev snd : pullback p q ⟶ Y := pullback.snd p q

variable (p q) in
abbrev productMap : pullback p q ⟶ Spec (.of k) := fst ≫ p

/-- The Chow ring and projection operations of the actual fibre product. -/
structure ProductChow (A : ChowVariety p) (B : ChowVariety q) where
  product : ChowVariety (productMap p q)
  dim_eq : product.dim = A.dim + B.dim
  fstProper : IsProper (fst (p := p) (q := q))
  sndProper : IsProper (snd (p := p) (q := q))
  fstFlat : Flat (fst (p := p) (q := q))
  sndFlat : Flat (snd (p := p) (q := q))
  fstPush : letI := fstProper; ProperChow product A fst
  sndPush : letI := sndProper; ProperChow product B snd
  fstPull : letI := fstFlat; FlatChow product A fst
  sndPull : letI := sndFlat; FlatChow product B snd

def productChowExistsType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    (A : ChowVariety p) (B : ChowVariety q), Nonempty (ProductChow A B)

def graph (f : X ⟶ Y) (hf : f ≫ q = p) : X ⟶ pullback p q :=
  pullback.lift (𝟙 X) f ((Category.id_comp p).trans hf.symm)

/-- The class of the structure sheaf of the graph in the dimension of the source. -/
def graphClass {A : ChowVariety p} {B : ChowVariety q} (D : ProductChow A B)
    (f : X ⟶ Y) (hf : f ≫ q = p) : D.product.chow (A.dim : ℤ) :=
  letI := D.product.noetherian
  cycleClass _ (moduleCycle _ (closedModule (graph f hf)))

def graphPullbackType :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    {A : ChowVariety p} {B : ChowVariety q} (_D : ProductChow A B)
    (f : X ⟶ Y) (_hf : f ≫ q = p) (j : ℤ), B.graded j → A.graded j

/-- Pullback by intersection with the graph and pushforward to the source. -/
def graphPullbackValue : graphPullbackType.{u} :=
  fun D f hf j b =>
    letI := D.product.noetherian
    letI := D.fstProper
    letI := D.sndFlat
    D.fstPush.push _ (dimensionProduct D.product.ring (graphClass D f hf) (D.sndPull.pull j b))

def graphIntersectionType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    {A : ChowVariety p} {B : ChowVariety q} (D : ProductChow A B)
    (f : X ⟶ Y) (hf : f ≫ q = p) [IsProper (graph f hf)]
    (J : ProperChow A D.product (graph f hf))
    (j : ℤ) (a : A.graded j),
    letI := D.product.noetherian
    letI := D.fstFlat
    dimensionProduct D.product.ring (graphClass D f hf) (D.fstPull.pull j a) =
      J.push _ a

def agreesWithFlatType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    {A : ChowVariety p} {B : ChowVariety q} (D : ProductChow A B)
    (f : X ⟶ Y) (hf : f ≫ q = p) [Flat f] (F : FlatChow A B f)
    (j : ℤ) (b : B.graded j),
    graphPullbackValue D f hf j b = F.pull j b

def compFlatType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y Z : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)} {s : Z ⟶ Spec (.of k)}
    {A : ChowVariety p} {B : ChowVariety q} {C : ChowVariety s}
    (D : ProductChow A B) (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : f ≫ q = p) (_hg : g ≫ s = q)
    [Flat g] [Flat (f ≫ g)]
    (G : FlatChow B C g) (H : FlatChow A C (f ≫ g))
    (j : ℤ) (b : C.graded j),
    graphPullbackValue D f hf j (G.pull j b) = H.pull j b

def projectionFormulaType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    {A : ChowVariety p} {B : ChowVariety q} (D : ProductChow A B)
    (f : X ⟶ Y) (hf : f ≫ q = p) [IsProper f] (P : ProperChow A B f)
    (r j : ℤ) (a : A.chow r) (b : B.graded j),
    letI := A.noetherian
    letI := B.noetherian
    P.push (r - j) (dimensionProduct A.ring a (graphPullbackValue D f hf j b)) =
      dimensionProduct B.ring (P.push r a) b

/-- For disconnected varieties, pull back to each source component along its
restriction of the map. Proper pushforward into a target component sums the
pushforwards from the source components mapping into it. -/
def componentwiseProjectionFormulaType : Prop := by
  classical
  exact ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    {ι κ : Type u} [Finite ι] [Finite κ]
    (EX : ComponentPresentation p ι) (EY : ComponentPresentation q κ)
    (f : X ⟶ Y) [IsProper f], f ≫ q = p →
    ∀ (A : ∀ i, ChowVariety (EX.inclusion i ≫ p))
      (B : ∀ v, ChowVariety (EY.inclusion v ≫ q)),
    ∃ (t : ι → κ) (g : ∀ i, EX.scheme i ⟶ EY.scheme (t i))
      (hg : ∀ i, IsProper (g i))
      (_hw : ∀ i, g i ≫ EY.inclusion (t i) = EX.inclusion i ≫ f)
      (hc : ∀ i, g i ≫ (EY.inclusion (t i) ≫ q) = EX.inclusion i ≫ p),
    ∀ (D : ∀ i, ProductChow (A i) (B (t i)))
      (P : ∀ i, letI := hg i; ProperChow (A i) (B (t i)) (g i))
      (r j : ℤ) (a : ∀ i, (A i).chow r) (b : ∀ v, (B v).graded j) (v : κ),
    letI := Fintype.ofFinite ι
    letI (i : ι) := (A i).noetherian
    letI (v : κ) := (B v).noetherian
    letI (i : ι) := hg i
    (∑ i, if h : t i = v then
      cast (congrArg (fun w => (B w).chow (r - j)) h)
        ((P i).push (r - j)
          (dimensionProduct (A i).ring (a i)
            (graphPullbackValue (D i) (g i) (hc i) j (b (t i)))))
      else 0) =
    dimensionProduct (B v).ring
      (∑ i, if h : t i = v then
        cast (congrArg (fun w => (B w).chow r) h) ((P i).push r (a i))
        else 0) (b v)

section Ambient

variable {ι κ μ : Type u}

/-- Integral Chow rings on the indicated clopen components. -/
structure ComponentRings (E : ComponentPresentation p ι) where
  ring : ∀ i, DirectSum.GCommRing (ComponentChow E i)
  isIntersectionRing : ∀ i,
    letI := E.integral i
    letI := E.noetherian i
    IsIntersectionRing (E.dim i) (E.dimension i) (ring i)

def ComponentRings.variety {E : ComponentPresentation p ι} (R : ComponentRings E) (i : ι) :
    ChowVariety (E.inclusion i ≫ p) :=
  ⟨E.integral i, E.noetherian i, E.smooth i, E.projective i, E.dim i, E.dimension i,
    R.ring i, R.isIntersectionRing i⟩

abbrev ComponentProducts {EX : ComponentPresentation p ι} {EY : ComponentPresentation q κ}
    (RX : ComponentRings EX) (RY : ComponentRings EY) :=
  ∀ i v, ProductChow (RX.variety i) (RY.variety v)

def blockInclusion (EX : ComponentPresentation p ι) (EY : ComponentPresentation q κ)
    (i : ι) (v : κ) :
    pullback (EX.inclusion i ≫ p) (EY.inclusion v ≫ q) ⟶ pullback p q :=
  pullback.map _ _ p q (EX.inclusion i) (EY.inclusion v) (𝟙 _)
    (Category.comp_id _) (Category.comp_id _)

/-- The product blocks are the actual clopen subschemes of the fibre product. -/
structure ProductBlockCover (EX : ComponentPresentation p ι) (EY : ComponentPresentation q κ) where
  isOpen : ∀ i v, IsOpenImmersion (blockInclusion EX EY i v)
  isClosed : ∀ i v, IsClosedImmersion (blockInclusion EX EY i v)
  disjoint : Pairwise fun a b : ι × κ =>
    Disjoint (Set.range (blockInclusion EX EY a.1 a.2))
      (Set.range (blockInclusion EX EY b.1 b.2))
  cover : (⋃ a : ι × κ, Set.range (blockInclusion EX EY a.1 a.2)) = Set.univ

def ProductBlockCover.presentation
    {EX : ComponentPresentation p ι} {EY : ComponentPresentation q κ}
    {RX : ComponentRings EX} {RY : ComponentRings EY}
    (C : ProductBlockCover EX EY) (D : ComponentProducts RX RY) :
    ComponentPresentation (productMap p q) (ι × κ) where
  scheme a := pullback (EX.inclusion a.1 ≫ p) (EY.inclusion a.2 ≫ q)
  inclusion a := blockInclusion EX EY a.1 a.2
  isOpen a := C.isOpen a.1 a.2
  isClosed a := C.isClosed a.1 a.2
  integral a := (D a.1 a.2).product.integral
  noetherian a := (D a.1 a.2).product.noetherian
  smooth a := by
    have h : blockInclusion EX EY a.1 a.2 ≫ productMap p q =
        productMap (EX.inclusion a.1 ≫ p) (EY.inclusion a.2 ≫ q) := by
      simp [blockInclusion, Category.assoc]
    exact h.symm ▸ (D a.1 a.2).product.smooth
  projective a := by
    have h : blockInclusion EX EY a.1 a.2 ≫ productMap p q =
        productMap (EX.inclusion a.1 ≫ p) (EY.inclusion a.2 ≫ q) := by
      simp [blockInclusion, Category.assoc]
    exact h.symm ▸ (D a.1 a.2).product.projective
  dim a := (D a.1 a.2).product.dim
  dimension a := (D a.1 a.2).product.dimension
  disjoint := C.disjoint
  cover := C.cover

abbrev ChowSplitting [IsNoetherian X] (E : ComponentPresentation p ι) :=
  ∀ r : ℤ, Chow X r ≃+ (∀ i, @Chow (E.scheme i) (E.noetherian i) r)

/-- The dimension-`r` part of the fundamental class of the actual graph.
Taking all dimensions permits source components of unequal dimensions. -/
def ambientGraphClass [IsNoetherian (pullback p q)] (f : X ⟶ Y) (hf : f ≫ q = p)
    (r : ℤ) : Chow (pullback p q) r :=
  cycleClass r (moduleCycle r (closedModule (graph f hf)))

/-- Codimension-graded flat pullback induced by the original scheme map. -/
def IsActualGradedFlatPull
    [IsNoetherian X] [IsNoetherian Y]
    (EX : ComponentPresentation p ι) (EY : ComponentPresentation q κ)
    (f : X ⟶ Y) [Flat f]
    (F : ∀ j, (∀ v, ComponentChow EY v j) →+ (∀ i, ComponentChow EX i j)) : Prop :=
  ∃ (t : ι → κ) (g : ∀ i, EX.scheme i ⟶ EY.scheme (t i))
    (e : ι → ℕ) (hd : ∀ i, EY.dim (t i) + e i = EX.dim i),
    (∀ i, g i ≫ EY.inclusion (t i) = EX.inclusion i ≫ f) ∧
      IsAmbientFlatPull EX EY f t e hd F

def blockSndPull {EX : ComponentPresentation p ι} {EY : ComponentPresentation q κ}
    {RX : ComponentRings EX} {RY : ComponentRings EY}
    (C : ProductBlockCover EX EY) (D : ComponentProducts RX RY) (j : ℤ) :
    (∀ v, ComponentChow EY v j) →+ (∀ a, ComponentChow (C.presentation D) a j) :=
  AddMonoidHom.pi fun a =>
    letI := (D a.1 a.2).sndFlat
    ((D a.1 a.2).sndPull.pull j).comp (Pi.evalAddMonoidHom
      (fun v => ComponentChow EY v j) a.2)

/-- Multiply the dimensional ambient class with a codimension-graded class
using the Chow ring on each clopen component. -/
def ambientDimensionProduct [IsNoetherian X] {E : ComponentPresentation p ι}
    (R : ComponentRings E) (d : ChowSplitting E) {r j : ℤ}
    (a : Chow X r) (b : ∀ i, ComponentChow E i j) : Chow X (r - j) :=
  (d _).symm fun i =>
    letI := E.noetherian i
    dimensionProduct (R.ring i) (d r a i) (b i)

def productRings {EX : ComponentPresentation p ι} {EY : ComponentPresentation q κ}
    {RX : ComponentRings EX} {RY : ComponentRings EY}
    (C : ProductBlockCover EX EY) (D : ComponentProducts RX RY) :
    ComponentRings (C.presentation D) :=
  ⟨fun a => (D a.1 a.2).product.ring, fun a => (D a.1 a.2).product.isIntersectionRing⟩

/-- Apply the ambient graph formula in the source dimension of each requested
coordinate. Product, pullback and pushforward are taken on the actual product. -/
def ambientGraphPullbackType :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}} [IsNoetherian X]
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)} [IsNoetherian (pullback p q)]
    {ι κ : Type u} {EX : ComponentPresentation p ι} {EY : ComponentPresentation q κ}
    {RX : ComponentRings EX} {RY : ComponentRings EY}
    (C : ProductBlockCover EX EY) (D : ComponentProducts RX RY)
    (_DX : ChowSplitting EX) (_DW : ChowSplitting (C.presentation D))
    (_PX : ∀ r, Chow (pullback p q) r →+ Chow X r)
    (f : X ⟶ Y) (_hf : f ≫ q = p) (j : ℤ),
    (∀ v, ComponentChow EY v j) → (∀ i, ComponentChow EX i j)

def ambientGraphPullbackValue : ambientGraphPullbackType.{u} :=
  fun C D DX DW PX f hf j b i =>
    DX _ (PX _ (ambientDimensionProduct (productRings C D) DW
      (ambientGraphClass f hf _) (blockSndPull C D j b))) i

/-- The graph class on a block is zero off the image component, and is the
class of the restricted graph on that component, in every dimension. -/
def graphClassOnBlocksType : Prop := by
  classical
  exact ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)} [IsNoetherian (pullback p q)]
    [IsSeparated q]
    {ι κ : Type u} [Finite ι] [Finite κ]
    {EX : ComponentPresentation p ι} {EY : ComponentPresentation q κ}
    {RX : ComponentRings EX} {RY : ComponentRings EY}
    (C : ProductBlockCover EX EY) (D : ComponentProducts RX RY)
    (DW : ChowSplitting (C.presentation D)),
    IsChowDecomposition (C.presentation D) DW →
    ∀ (f : X ⟶ Y) (hf : f ≫ q = p)
      (t : ι → κ) (g : ∀ i, EX.scheme i ⟶ EY.scheme (t i)),
      (∀ i, g i ≫ EY.inclusion (t i) = EX.inclusion i ≫ f) →
    ∀ (hc : ∀ i, g i ≫ (EY.inclusion (t i) ≫ q) = EX.inclusion i ≫ p)
      (r : ℤ) (i : ι) (v : κ),
      DW r (ambientGraphClass f hf r) (i, v) =
        if h : t i = v then
          cast (congrArg (fun w => (D i w).product.chow r) h)
            (letI := (D i (t i)).product.noetherian
             cycleClass r (moduleCycle r (closedModule (graph (g i) (hc i)))))
        else 0

/-- Data for the ambient graph formula, with the actual pushforward and
canonical Chow decompositions of the source and product. -/
structure AmbientProductChow
    [IsNoetherian X] [IsNoetherian (pullback p q)]
    {EX : ComponentPresentation p ι} {EY : ComponentPresentation q κ}
    (RX : ComponentRings EX) (RY : ComponentRings EY) where
  cover : ProductBlockCover EX EY
  block : ComponentProducts RX RY
  sourceCoordinates : ChowSplitting EX
  sourceDecomposition : IsChowDecomposition EX sourceCoordinates
  productCoordinates : ChowSplitting (cover.presentation block)
  productDecomposition : IsChowDecomposition (cover.presentation block) productCoordinates
  fstProper : IsProper (fst (p := p) (q := q))
  fstPush : ∀ r, Chow (pullback p q) r →+ Chow X r
  fstPushLifts : letI := fstProper; ∀ r, LiftsProperPush (fst (p := p) (q := q)) r (fstPush r)

abbrev AmbientProductChow.pullback
    [IsNoetherian X] [IsNoetherian (pullback p q)]
    {EX : ComponentPresentation p ι} {EY : ComponentPresentation q κ}
    {RX : ComponentRings EX} {RY : ComponentRings EY}
    (P : AmbientProductChow RX RY) (f : X ⟶ Y) (hf : f ≫ q = p) (j : ℤ) :=
  ambientGraphPullbackValue P.cover P.block P.sourceCoordinates P.productCoordinates
    P.fstPush f hf j

def ambientProductChowExistsType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    [IsNoetherian X] [IsNoetherian (pullback p q)]
    {ι κ : Type u} [Finite ι] [Finite κ]
    {EX : ComponentPresentation p ι} {EY : ComponentPresentation q κ}
    (RX : ComponentRings EX) (RY : ComponentRings EY),
    ClassicallyProjective p → ClassicallyProjective q → Nonempty (AmbientProductChow RX RY)

def ambientProductSndPullType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    [IsNoetherian Y] [IsNoetherian (pullback p q)] [Flat p]
    {ι κ : Type u} [Finite ι] [Finite κ]
    {EX : ComponentPresentation p ι} {EY : ComponentPresentation q κ}
    {RX : ComponentRings EX} {RY : ComponentRings EY}
    (C : ProductBlockCover EX EY) (D : ComponentProducts RX RY),
    ClassicallyProjective p → ClassicallyProjective q →
    IsActualGradedFlatPull (C.presentation D) EY (snd (p := p) (q := q)) (blockSndPull C D)

def ambientGraphPullbackOnComponentsType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    [IsNoetherian X] [IsNoetherian (pullback p q)] [IsSeparated q]
    {ι κ : Type u} [Finite ι] [Finite κ]
    {EX : ComponentPresentation p ι} {EY : ComponentPresentation q κ}
    {RX : ComponentRings EX} {RY : ComponentRings EY} (P : AmbientProductChow RX RY),
    ClassicallyProjective p →
    ∀ (f : X ⟶ Y) (hf : f ≫ q = p)
      (t : ι → κ) (g : ∀ i, EX.scheme i ⟶ EY.scheme (t i)),
    (∀ i, g i ≫ EY.inclusion (t i) = EX.inclusion i ≫ f) →
    ∀ (hc : ∀ i, g i ≫ (EY.inclusion (t i) ≫ q) = EX.inclusion i ≫ p)
      (j : ℤ) (b : ∀ v, ComponentChow EY v j) (i : ι),
      P.pullback f hf j b i = graphPullbackValue (P.block i (t i)) (g i) (hc i) j (b (t i))

def ambientProjectionFormulaType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    [IsNoetherian X] [IsNoetherian Y] [IsNoetherian (pullback p q)]
    {ι κ : Type u} [Finite ι] [Finite κ]
    {EX : ComponentPresentation p ι} {EY : ComponentPresentation q κ}
    {RX : ComponentRings EX} {RY : ComponentRings EY} (P : AmbientProductChow RX RY),
    ClassicallyProjective p → ClassicallyProjective q →
    ∀ (f : X ⟶ Y) (hf : f ≫ q = p) [IsProper f]
      (push : ∀ r, Chow X r →+ Chow Y r),
      (∀ r, LiftsProperPush f r (push r)) →
    ∀ (DY : ChowSplitting EY), IsChowDecomposition EY DY →
    ∀ (r j : ℤ) (a : Chow X r) (b : ∀ v, ComponentChow EY v j),
      push (r - j) (ambientDimensionProduct RX P.sourceCoordinates a (P.pullback f hf j b)) =
        ambientDimensionProduct RY DY (push r a) b

def ambientAgreesWithFlatType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    [IsNoetherian X] [IsNoetherian Y] [IsNoetherian (pullback p q)]
    {ι κ : Type u} [Finite ι] [Finite κ]
    {EX : ComponentPresentation p ι} {EY : ComponentPresentation q κ}
    {RX : ComponentRings EX} {RY : ComponentRings EY} (P : AmbientProductChow RX RY),
    ClassicallyProjective p → ClassicallyProjective q →
    ∀ (f : X ⟶ Y) (hf : f ≫ q = p) [Flat f]
      (F : ∀ j, (∀ v, ComponentChow EY v j) →+ (∀ i, ComponentChow EX i j)),
    IsActualGradedFlatPull EX EY f F →
    ∀ (j : ℤ) (b : ∀ v, ComponentChow EY v j), P.pullback f hf j b = F j b

def ambientCompFlatType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y Z : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)} {s : Z ⟶ Spec (.of k)}
    [IsNoetherian X] [IsNoetherian Y] [IsNoetherian Z] [IsNoetherian (pullback p q)]
    {ι κ μ : Type u} [Finite ι] [Finite κ] [Finite μ]
    {EX : ComponentPresentation p ι} {EY : ComponentPresentation q κ}
    {EZ : ComponentPresentation s μ}
    {RX : ComponentRings EX} {RY : ComponentRings EY} (P : AmbientProductChow RX RY),
    ClassicallyProjective p → ClassicallyProjective q → ClassicallyProjective s →
    ∀ (f : X ⟶ Y) (g : Y ⟶ Z) (hf : f ≫ q = p), g ≫ s = q →
    ∀ [Flat g] [Flat (f ≫ g)]
      (G : ∀ j, (∀ w, ComponentChow EZ w j) →+ (∀ v, ComponentChow EY v j))
      (H : ∀ j, (∀ w, ComponentChow EZ w j) →+ (∀ i, ComponentChow EX i j)),
    IsActualGradedFlatPull EY EZ g G → IsActualGradedFlatPull EX EZ (f ≫ g) H →
    ∀ (j : ℤ) (b : ∀ w, ComponentChow EZ w j), P.pullback f hf j (G j b) = H j b

end Ambient

end

end Specs.SchemeFoundations.GraphPullbackAndChowProjection
