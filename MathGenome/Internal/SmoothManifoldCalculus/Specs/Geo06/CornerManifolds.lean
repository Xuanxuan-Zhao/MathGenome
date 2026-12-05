import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OpenSubmanifoldsAndProducts
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Corners.Products
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-! The chart and tangent interfaces for GEO-06 D01.02. The smooth
specialization uses the shared MathGenome corner charts and manifolds. -/
namespace Specs.Geo06.CornerManifolds

open Set
open _root_.SmoothManifolds
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
open _root_.SmoothManifolds.CornerData _root_.SmoothManifolds.CornerProductData
open _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BoundaryData
open scoped ContDiff

set_option linter.unusedVariables false
set_option linter.checkUnivs false

universe u v

def CornerCompatibleAt (r : ℕ∞) {n : ℕ} {M : Type u} [TopologicalSpace M]
    (c d : CornerChart n M) : Prop :=
  let e := c.2.symm.trans d.2
  OrthantMapContDiffOn r e.source (fun x => e x.val) ∧
    OrthantMapContDiffOn r e.target (fun x => e.symm x.val)

def IsCornerAtlas (r : ℕ∞) {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart n M)) : Prop :=
  (∀ p : M, ∃ c ∈ A, p ∈ c.2.source) ∧
    ∀ c ∈ A, ∀ d ∈ A, CornerCompatibleAt r c d

def maximalExtensionAt (r : ℕ∞) {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart n M)) : Set (CornerChart n M) :=
  {c | ∀ d ∈ A, CornerCompatibleAt r c d}

def IsMaximalCornerAtlas (r : ℕ∞) {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart n M)) : Prop :=
  IsCornerAtlas r A ∧ ∀ B, IsCornerAtlas r B → A ⊆ B → B = A

structure CornerManifoldAt (r : ℕ∞) (n : ℕ) (M : Type u) [TopologicalSpace M] where
  hausdorff : T2Space M
  secondCountable : SecondCountableTopology M
  atlas : Set (CornerChart n M)
  maximal : IsMaximalCornerAtlas r atlas

/-- The coordinate agreement is imposed on the actual chart domain. -/
def CornerMapContDiffIn (r : ℕ∞) {n m : ℕ} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (A : Set (CornerChart n M)) (B : Set (CornerChart m N)) (f : M → N) : Prop :=
  Continuous f ∧ ∀ c ∈ A, ∀ d ∈ B,
    OrthantMapContDiffOn r {x | x ∈ c.2.target ∧ f (c.2.symm x) ∈ d.2.source}
      (fun x => d.2 (f (c.2.symm x.val)))

/-- A total ambient representative for use with derivatives within the actual
domain. Values outside the orthant are immaterial to the derivative. -/
noncomputable def orthantDerivative {n : ℕ} {k : Fin (n + 1)} {F : Type v}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Set (Orthant n k)) (f : Orthant n k → F) (x : Orthant n k) :
    Euclidean n →L[ℝ] F := by
  classical
  exact fderivWithin ℝ (fun z => if h : z ∈ orthantSet n k then f ⟨z, h⟩ else 0)
    (Subtype.val '' s) x.val

abbrev CornerChartAt {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart n M)) (p : M) :=
  {c : CornerChart n M // c ∈ A ∧ p ∈ c.2.source}

noncomputable def transitionDerivative {n : ℕ} {M : Type u} [TopologicalSpace M]
    (c d : CornerChart n M) (p : M) : Euclidean n →L[ℝ] Euclidean n :=
  let e := c.2.symm.trans d.2
  orthantDerivative e.source (fun x => (e x).val) (c.2 p)

/-- A tangent vector gives one full ambient vector in each chart at p,
related by the actual transition derivatives. -/
noncomputable def tangentFiber {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart n M)) (p : M) : Submodule ℝ (CornerChartAt A p → Euclidean n) where
  carrier := {v | ∀ c d, transitionDerivative c.val d.val p (v c) = v d}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb c d
    change transitionDerivative c.val d.val p (a c + b c) = a d + b d
    rw [map_add, ha c d, hb c d]
  smul_mem' := by
    intro t a ha c d
    change transitionDerivative c.val d.val p (t • a c) = t • a d
    rw [map_smul, ha c d]

def CornerChartType := type_of% @CornerChart
def CornerChartValue : CornerChartType.{u} := @CornerChart
def CornerManifoldType := type_of% @CornerManifold
def CornerManifoldValue : CornerManifoldType.{u} := @CornerManifold
def CornerCompatibleAtType := type_of% @CornerCompatibleAt
def CornerCompatibleAtValue : CornerCompatibleAtType.{u} := @CornerCompatibleAt
def IsCornerAtlasType := type_of% @IsCornerAtlas
def IsCornerAtlasValue : IsCornerAtlasType.{u} := @IsCornerAtlas
def maximalExtensionAtType := type_of% @maximalExtensionAt
def maximalExtensionAtValue : maximalExtensionAtType.{u} := @maximalExtensionAt
def IsMaximalCornerAtlasType := type_of% @IsMaximalCornerAtlas
def IsMaximalCornerAtlasValue : IsMaximalCornerAtlasType.{u} := @IsMaximalCornerAtlas
def CornerManifoldAtType := type_of% @CornerManifoldAt
def CornerManifoldAtValue : CornerManifoldAtType.{u} := @CornerManifoldAt
def CornerMapContDiffInType :=
  (r : ℕ∞) → {n m : ℕ} → {M : Type u} → {N : Type v} →
  [TopologicalSpace M] → [TopologicalSpace N] →
  Set (CornerChart n M) → Set (CornerChart m N) → (M → N) → Prop

def CornerMapContDiffInValue : CornerMapContDiffInType.{u,v} := @CornerMapContDiffIn.{u,v}
def orthantDerivativeType := type_of% @orthantDerivative
noncomputable def orthantDerivativeValue : orthantDerivativeType.{v} := @orthantDerivative
def transitionDerivativeType := type_of% @transitionDerivative
noncomputable def transitionDerivativeValue : transitionDerivativeType.{u} := @transitionDerivative
def tangentFiberType := type_of% @tangentFiber
noncomputable def tangentFiberValue : tangentFiberType.{u} := @tangentFiber
def ordinaryCornerChartType := type_of% @ordinaryCornerChart
def ordinaryCornerChartValue : ordinaryCornerChartType.{u} := @ordinaryCornerChart
def productChartType := type_of% @CornerProductData.productChart
def productChartValue : productChartType.{u,v} := @CornerProductData.productChart

def maximalExtensionAt_isMaximalType : Prop :=
  ∀ {r : ℕ∞} {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Set (CornerChart n M)},
    IsCornerAtlas r A →
      IsMaximalCornerAtlas r (maximalExtensionAt r A) ∧ A ⊆ maximalExtensionAt r A

def exists_unique_maximalExtensionAtType : Prop :=
  ∀ {r : ℕ∞} {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Set (CornerChart n M)},
    IsCornerAtlas r A → ∃! B, IsMaximalCornerAtlas r B ∧ A ⊆ B

def isCornerAtlas_of_leType : Prop :=
  ∀ {r s : ℕ∞} {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Set (CornerChart n M)},
    r ≤ s → IsCornerAtlas s A → IsCornerAtlas r A

def smooth_atlas_at_regularityType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : CornerManifold n M) (r : ℕ∞),
    ∃ T : CornerManifoldAt r n M,
      T.atlas = maximalExtensionAt r S.atlas ∧ S.atlas ⊆ T.atlas

def smooth_specializationType : Prop :=
  (∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : CornerManifold n M),
    ∃ T : CornerManifoldAt (⊤ : ℕ∞) n M, T.atlas = S.atlas) ∧
  (∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (T : CornerManifoldAt (⊤ : ℕ∞) n M),
    ∃ S : CornerManifold n M, S.atlas = T.atlas)

def cornerMap_smoothAtlas_iffType : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (r : ℕ∞) (S : CornerManifold n M) (T : CornerManifold m N) (f : M → N),
    CornerMapContDiffIn r S.atlas T.atlas f ↔ CornerMapContDiff r S T f

def uniqueDiffOn_orthantDomainType : Prop :=
  ∀ {n : ℕ} {k : Fin (n + 1)} {s : Set (Orthant n k)}, IsOpen s →
    UniqueDiffOn ℝ (Subtype.val '' s : Set (Euclidean n))

def iteratedFDeriv_eq_of_orthant_extensionsType : Prop :=
  ∀ {n : ℕ} {k : Fin (n + 1)} {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℕ∞} {s : Set (Orthant n k)} (hs : IsOpen s)
    {U V : Set (Euclidean n)} (hU : IsOpen U) (hV : IsOpen V)
    {f g : Euclidean n → F} (hf : ContDiffOn ℝ r f U) (hg : ContDiffOn ℝ r g V)
    (hfg : ∀ y ∈ s, (y : Euclidean n) ∈ U → (y : Euclidean n) ∈ V → f y = g y)
    {x : Orthant n k} (hx : x ∈ s) (hxU : (x : Euclidean n) ∈ U)
    (hxV : (x : Euclidean n) ∈ V) (j : ℕ) (hj : (j : ℕ∞) ≤ r),
    iteratedFDeriv ℝ j f (x : Euclidean n) = iteratedFDeriv ℝ j g (x : Euclidean n)

def orthantDerivative_eq_fderivType : Prop :=
  ∀ {n : ℕ} {k : Fin (n + 1)} {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set (Orthant n k)} (hs : IsOpen s) {x : Orthant n k} (hx : x ∈ s)
    {f : Orthant n k → F} {U : Set (Euclidean n)} (hU : IsOpen U) (hxU : x.val ∈ U)
    {g : Euclidean n → F} (hg : DifferentiableAt ℝ g x.val)
    (heq : ∀ y ∈ s, y.val ∈ U → g y.val = f y),
    orthantDerivative s f x = fderiv ℝ g x.val

def transitionDerivative_idType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (c : CornerChart n M) (p : M) (hp : p ∈ c.2.source),
    transitionDerivative c c p = ContinuousLinearMap.id ℝ (Euclidean n)

def transitionDerivative_compType : Prop :=
  ∀ {r : ℕ∞} {n : ℕ} {M : Type u} [TopologicalSpace M] (hr : 1 ≤ r)
    (c d e : CornerChart n M) (p : M)
    (hc : p ∈ c.2.source) (hd : p ∈ d.2.source) (he : p ∈ e.2.source),
    CornerCompatibleAt r c d → CornerCompatibleAt r d e → CornerCompatibleAt r c e →
    (transitionDerivative d e p).comp (transitionDerivative c d p) =
      transitionDerivative c e p

def tangentFiber_coordinatesType : Prop :=
  ∀ {r : ℕ∞} {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Set (CornerChart n M)}
    (hr : 1 ≤ r) (hA : IsCornerAtlas r A) (p : M),
    (Nonempty (CornerChartAt A p)) ∧
      ∀ c : CornerChartAt A p, ∃ e : tangentFiber A p ≃ₗ[ℝ] Euclidean n,
        (∀ v : tangentFiber A p, e v = v.val c) ∧
        ∀ w : Euclidean n, ∀ d : CornerChartAt A p,
          (e.symm w).val d = transitionDerivative c.val d.val p w

abbrev ordinaryCorner_structureType :=
  Specs.SmoothManifolds.Corners.Products.ordinary_corner_bridgeType.{u}

abbrev product_corner_structureType :=
  Specs.SmoothManifolds.Corners.Products.product_corner_structureType.{u,v}

abbrev product_corner_projectionsType :=
  Specs.SmoothManifolds.Corners.Products.product_projectionsType.{u}

/-- A mixed ordinary atlas retains its original chart domains and each
chart's ordinary model kind before the linear coordinate change. -/
def mixedOrdinaryCornerAtlas {n : ℕ} {M : Type u} [TopologicalSpace M]
    (E : ∀ a, ModelOrthantCoordinates n a)
    (A : Set (Specs.Geo06.ManifoldModels.MixedModelChartValue n M)) :
    Set (CornerChart n M) :=
  (fun c => ordinaryCornerChart (E c.1) c.2) '' A

def mixedOrdinaryCornerAtlasType := type_of% @mixedOrdinaryCornerAtlas
def mixedOrdinaryCornerAtlasValue : mixedOrdinaryCornerAtlasType.{u} := @mixedOrdinaryCornerAtlas

def mixedOrdinaryCorner_structureType : Prop :=
  ∀ {r : ℕ∞} {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    (A : Set (Specs.Geo06.ManifoldModels.MixedModelChartValue n M))
    (E : ∀ a, ModelOrthantCoordinates n a),
    Specs.Geo06.SmoothAtlases.IsMixedContDiffAtlas r A →
    ∃ S : CornerManifoldAt r n M, S.atlas = maximalExtensionAt r (mixedOrdinaryCornerAtlas E A) ∧
      mixedOrdinaryCornerAtlas E A ⊆ S.atlas

/-- Even with two half-space factors both families of constraints occur in the
original product charts. No assumption on intrinsic boundaries is needed. -/
def cornerProduct_originalChartsType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (E : ModelOrthantCoordinates n a) (F : ModelOrthantCoordinates m b)
    (C : ProductCoordinateFamily n m),
    ∃ P : CornerManifold (n + m) (M × N),
      P.atlas = cornerMaximalExtension
        (productAtlas C (ordinaryCornerAtlas E S.smoothStructure.val)
          (ordinaryCornerAtlas F T.smoothStructure.val)) ∧
      ∀ c ∈ S.smoothStructure.val, ∀ d ∈ T.smoothStructure.val,
        let e := CornerProductData.productChart C (ordinaryCornerChart E c) (ordinaryCornerChart F d)
        e ∈ P.atlas ∧ e.2.source = c.source ×ˢ d.source ∧
          e.1.val = (modelConstraintCount n a).val + (modelConstraintCount m b).val ∧
          ∀ p : M × N, (e.2 p).val =
            (C (modelConstraintCount n a) (modelConstraintCount m b)).linearEquiv
              (E.linearEquiv (c p.1).val, F.linearEquiv (d p.2).val)

def ordinaryCoordinates_existsType : Prop :=
  (∀ n a, Nonempty (ModelOrthantCoordinates n a)) ∧
    ∀ n, ∃ E : ModelOrthantCoordinates (n + 1) .halfSpace,
      ∀ x, E.linearEquiv x 0 = x (Fin.last n)

def productCoordinates_existsType : Prop :=
  ∀ n m, ∃ C : ProductCoordinateFamily n m, ∀ k l, Nonempty (ProductLabels (C k l))

/-- Compare any ordinary product constructed from smoothly equivalent factor
presentations with the product of the original corner realizations. -/
def ordinaryProduct_eq_cornerProductType : Prop :=
  ∀ {n m : ℕ} {a b a' b' k : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (S' : SmoothManifold n a' M) (T' : SmoothManifold m b' N),
    IsSmoothMap S S' id → IsSmoothMap S' S id →
    IsSmoothMap T T' id → IsSmoothMap T' T id →
    ∀ (D : ProductData.ProductCoordinates n a' m b' k)
      (P : SmoothManifold (n + m) k (M × N)),
      P.smoothStructure.val = AtlasData.maximalExtension (⊤ : ℕ∞)
        (ProductData.productAtlas D S'.smoothStructure.val T'.smoothStructure.val) →
      ∀ (E : ModelOrthantCoordinates n a) (F : ModelOrthantCoordinates m b)
        (G : ModelOrthantCoordinates (n + m) k) (C : ProductCoordinateFamily n m),
        cornerMaximalExtension (ordinaryCornerAtlas G P.smoothStructure.val) =
          cornerMaximalExtension (CornerProductData.productAtlas C
            (cornerMaximalExtension (ordinaryCornerAtlas E S.smoothStructure.val))
            (cornerMaximalExtension (ordinaryCornerAtlas F T.smoothStructure.val)))

/-- The comparison applies to the actual ordinary product of C01.05 with a
boundaryless second factor. The original factor atlases are used on the right. -/
def exists_rightBoundaryless_cornerComparisonType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N),
    intrinsicBoundary T = ∅ →
    ∃ T' : SmoothManifold m .euclidean N, IsSmoothMap T T' id ∧ IsSmoothMap T' T id ∧
    ∃ D : ProductData.ProductCoordinates n a m .euclidean
        (ProductData.productKind n a m .euclidean),
    ∃ P : SmoothManifold (n + m) (ProductData.productKind n a m .euclidean) (M × N),
      P.topologicalManifold.atlas = ProductData.productAtlas D S.smoothStructure.val T'.smoothStructure.val ∧
      P.smoothStructure.val = AtlasData.maximalExtension (⊤ : ℕ∞) P.topologicalManifold.atlas ∧
      ∀ (E : ModelOrthantCoordinates n a) (F : ModelOrthantCoordinates m b)
        (G : ModelOrthantCoordinates (n + m) (ProductData.productKind n a m .euclidean))
        (C : ProductCoordinateFamily n m),
        cornerMaximalExtension (ordinaryCornerAtlas G P.smoothStructure.val) =
          cornerMaximalExtension (CornerProductData.productAtlas C
            (cornerMaximalExtension (ordinaryCornerAtlas E S.smoothStructure.val))
            (cornerMaximalExtension (ordinaryCornerAtlas F T.smoothStructure.val)))

def exists_leftBoundaryless_cornerComparisonType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N),
    intrinsicBoundary S = ∅ →
    ∃ S' : SmoothManifold n .euclidean M, IsSmoothMap S S' id ∧ IsSmoothMap S' S id ∧
    ∃ D : ProductData.ProductCoordinates n .euclidean m b
        (ProductData.productKind n .euclidean m b),
    ∃ P : SmoothManifold (n + m) (ProductData.productKind n .euclidean m b) (M × N),
      P.topologicalManifold.atlas = ProductData.productAtlas D S'.smoothStructure.val T.smoothStructure.val ∧
      P.smoothStructure.val = AtlasData.maximalExtension (⊤ : ℕ∞) P.topologicalManifold.atlas ∧
      ∀ (E : ModelOrthantCoordinates n a) (F : ModelOrthantCoordinates m b)
        (G : ModelOrthantCoordinates (n + m) (ProductData.productKind n .euclidean m b))
        (C : ProductCoordinateFamily n m),
        cornerMaximalExtension (ordinaryCornerAtlas G P.smoothStructure.val) =
          cornerMaximalExtension (CornerProductData.productAtlas C
            (cornerMaximalExtension (ordinaryCornerAtlas E S.smoothStructure.val))
            (cornerMaximalExtension (ordinaryCornerAtlas F T.smoothStructure.val)))

def exists_boundaryless_cornerComparisonType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N),
    intrinsicBoundary S = ∅ → intrinsicBoundary T = ∅ →
    ∃ S' : SmoothManifold n .euclidean M, ∃ T' : SmoothManifold m .euclidean N,
    IsSmoothMap S S' id ∧ IsSmoothMap S' S id ∧ IsSmoothMap T T' id ∧ IsSmoothMap T' T id ∧
    ∃ D : ProductData.ProductCoordinates n .euclidean m .euclidean .euclidean,
    ∃ P : SmoothManifold (n + m) .euclidean (M × N),
      P.topologicalManifold.atlas = ProductData.productAtlas D S'.smoothStructure.val T'.smoothStructure.val ∧
      P.smoothStructure.val = AtlasData.maximalExtension (⊤ : ℕ∞) P.topologicalManifold.atlas ∧
      ∀ (E : ModelOrthantCoordinates n a) (F : ModelOrthantCoordinates m b)
        (G : ModelOrthantCoordinates (n + m) .euclidean) (C : ProductCoordinateFamily n m),
        cornerMaximalExtension (ordinaryCornerAtlas G P.smoothStructure.val) =
          cornerMaximalExtension (CornerProductData.productAtlas C
            (cornerMaximalExtension (ordinaryCornerAtlas E S.smoothStructure.val))
            (cornerMaximalExtension (ordinaryCornerAtlas F T.smoothStructure.val)))

end Specs.Geo06.CornerManifolds
