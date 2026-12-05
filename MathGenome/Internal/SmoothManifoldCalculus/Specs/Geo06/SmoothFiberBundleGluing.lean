import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OpenSubmanifoldsAndProducts

/-! The converse direction of GEO-06 D02.04. -/
namespace Specs.Geo06.SmoothFiberBundleGluing

open Set Topology
open _root_.SmoothManifolds
open ModelData AtlasData MapData BoundaryData ProductData
open Specs.Geo06.OpenSubmanifoldsAndProducts

universe u v w

/-- The change indexed by `i, j` takes fiber coordinates in chart `i` to
fiber coordinates in chart `j`. Its base argument lies in the actual overlap. -/
structure TransitionData {B : Type u} {ι : Type w} (U : ι → Set B) (F : Type v) where
  change : ∀ i j, (U i ∩ U j : Set B) → F → F
  self : ∀ i (b : U i) z, change i i ⟨b, b.property, b.property⟩ z = z
  cocycle : ∀ i j k {b : B} (hi : b ∈ U i) (hj : b ∈ U j) (hk : b ∈ U k) z,
    change j k ⟨b, hj, hk⟩ (change i j ⟨b, hi, hj⟩ z) = change i k ⟨b, hi, hk⟩ z

variable {B : Type u} {F : Type v} {ι : Type w} {U : ι → Set B}

abbrev LocalProducts (U : ι → Set B) (F : Type v) := Σ i, U i × F

def bundleSetoid (D : TransitionData U F) : Setoid (LocalProducts U F) where
  r x y := ∃ h : x.2.1.val ∈ U y.1,
    x.2.1.val = y.2.1.val ∧ D.change x.1 y.1 ⟨x.2.1, x.2.1.property, h⟩ x.2.2 = y.2.2
  iseqv := by
    constructor
    · rintro ⟨i, b, z⟩
      exact ⟨b.property, rfl, D.self i b z⟩
    · rintro ⟨i, ⟨b, hi⟩, z⟩ ⟨j, ⟨_, hj⟩, z'⟩ ⟨_, rfl, hz⟩
      refine ⟨hi, rfl, ?_⟩
      change D.change j i ⟨b, hj, hi⟩ z' = z
      change D.change i j ⟨b, hi, hj⟩ z = z' at hz
      exact (congrArg (D.change j i ⟨b, hj, hi⟩) hz.symm).trans
        ((D.cocycle i j i hi hj hi z).trans (D.self i ⟨b, hi⟩ z))
    · rintro ⟨i, ⟨b, hi⟩, z⟩ ⟨j, ⟨_, hj⟩, z'⟩ ⟨k, ⟨_, hk⟩, z''⟩
        ⟨_, rfl, hz⟩ ⟨_, rfl, hz'⟩
      refine ⟨hk, rfl, ?_⟩
      change D.change i k ⟨b, hi, hk⟩ z = z''
      change D.change i j ⟨b, hi, hj⟩ z = z' at hz
      change D.change j k ⟨b, hj, hk⟩ z' = z'' at hz'
      exact (D.cocycle i j k hi hj hk z).symm.trans
        ((congrArg (D.change j k ⟨b, hj, hk⟩) hz).trans hz')

abbrev TotalSpace (D : TransitionData U F) := Quotient (bundleSetoid D)

def includeProduct (D : TransitionData U F) (i : ι) (x : U i × F) : TotalSpace D :=
  Quotient.mk _ ⟨i, x⟩

def bundleProjection (D : TransitionData U F) : TotalSpace D → B :=
  Quotient.lift (fun x : LocalProducts U F => x.2.1.val)
    (fun _ _ h => h.choose_spec.1)

section Smooth

variable [TopologicalSpace B] [TopologicalSpace F]

/-- The transition has a smoothness test only on the open overlap. The
identity outside that overlap makes it a total function for this test. -/
noncomputable def transition (D : TransitionData U F) (i j : ι) (x : B × F) : B × F := by
  classical
  exact if h : x.1 ∈ U i ∩ U j then (x.1, D.change i j ⟨x.1, h⟩ x.2) else x

/-- A presentation of the ordinary smooth product in the shared model.
The Euclidean presentation of the fiber is smoothly equivalent to its
original atlas. -/
def IsProductPresentation {n m : ℕ} {a b : ModelKind}
    (S : SmoothManifold n a B) (T : SmoothManifold m b F)
    (P : SmoothManifold (n + m) (productKind n a m .euclidean) (B × F)) : Prop :=
  ∃ E : SmoothManifold m .euclidean F,
    IsSmoothMap T E id ∧ IsSmoothMap E T id ∧
      ∃ C : ProductCoordinates n a m .euclidean (productKind n a m .euclidean),
        PreservesFirstNormal C ∧
        P.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
          (productAtlas C S.smoothStructure.val E.smoothStructure.val) ∧
        IsSmoothMap P S Prod.fst

def exists_productPresentationType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {B : Type u} {F : Type v}
    [TopologicalSpace B] [TopologicalSpace F]
    (S : SmoothManifold n a B) (T : SmoothManifold m b F),
    intrinsicBoundary T = ∅ →
    ∃ P : SmoothManifold (n + m) (productKind n a m .euclidean) (B × F),
      IsProductPresentation S T P

/-- The ordinary product also exists with the boundaryless factor on the left.
The projection and component tests use the original atlases on both factors. -/
def exists_product_leftBoundarylessType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {B : Type u} {F : Type v}
    [TopologicalSpace B] [TopologicalSpace F]
    (S : SmoothManifold n a B) (T : SmoothManifold m b F),
    intrinsicBoundary S = ∅ →
    ∃ P : SmoothManifold (n + m) (productKind m b n .euclidean) (B × F),
      ProductMapProperty.{u,v,w} S T P

/-- Joint smoothness applies also to the reverse transitions, which the
cocycle identifies as the inverses. On each fiber both directions are smooth. -/
def HasSmoothTransitions {d m : ℕ} {k b : ModelKind} (T : SmoothManifold m b F)
    (D : TransitionData U F) (P : SmoothManifold d k (B × F)) : Prop :=
  (∀ i j, ManifoldSmoothOn P.smoothStructure.val P.smoothStructure.val
    (transition D i j) (Prod.fst ⁻¹' (U i ∩ U j))) ∧
  (∀ i j (x : (U i ∩ U j : Set B)), IsSmoothMap T T (D.change i j x))

/-- Both directions of the smooth product trivialization on its open sets.
The open set of the ambient product with first coordinate in `U i` is
canonically the product `U i × F`. -/
def SmoothProductChart {d : ℕ} {k : ModelKind} (D : TransitionData U F)
    (P : SmoothManifold d k (B × F)) (R : SmoothManifold d k (TotalSpace D))
    (i : ι) : Prop :=
  ∃ e : OpenPartialHomeomorph (TotalSpace D) (B × F),
    e.source = bundleProjection D ⁻¹' U i ∧ e.target = Prod.fst ⁻¹' U i ∧
    (∀ x ∈ e.source, (e x).1 = bundleProjection D x) ∧
    (∀ x : U i × F, e.symm (x.1.val, x.2) = includeProduct D i x) ∧
    ManifoldSmoothOn R.smoothStructure.val P.smoothStructure.val e e.source ∧
    ManifoldSmoothOn P.smoothStructure.val R.smoothStructure.val e.symm e.target

end Smooth

/-- Product charts with their given maps into the quotient, their exact images
and the indicated overlap formula. -/
def quotientProductChartsType : Prop :=
  ∀ {B : Type u} {F : Type v} {ι : Type w} [TopologicalSpace B] [TopologicalSpace F]
    {U : ι → Set B} (D : TransitionData U F),
    (∀ i, IsOpen (U i)) → (∀ b, ∃ i, b ∈ U i) →
    (∀ i j, ContinuousOn (transition D i j) (Prod.fst ⁻¹' (U i ∩ U j))) →
    Continuous (bundleProjection D) ∧
    (∀ i, IsOpen (bundleProjection D ⁻¹' U i) ∧
      ∃ e : (U i × F) ≃ₜ (bundleProjection D ⁻¹' U i : Set (TotalSpace D)),
        ∀ x, (e x).val = includeProduct D i x) ∧
    (∀ i j (b : (U i ∩ U j : Set B)) z,
      includeProduct D i (⟨b, b.property.1⟩, z) =
        includeProduct D j (⟨b, b.property.2⟩, D.change i j b z)) ∧
    (T2Space B → T2Space F → T2Space (TotalSpace D)) ∧
    (SecondCountableTopology B → SecondCountableTopology F →
      SecondCountableTopology (TotalSpace D))

def HasSmoothBundleRealization {n d : ℕ} {a k : ModelKind}
    {B : Type u} {F : Type v} {ι : Type w} [TopologicalSpace B] [TopologicalSpace F]
    {U : ι → Set B} (S : SmoothManifold n a B) (D : TransitionData U F)
    (P : SmoothManifold d k (B × F)) : Prop :=
  ∃ R : SmoothManifold d k (TotalSpace D),
    R.smoothStructure.val = maximalExtension (⊤ : ℕ∞) R.topologicalManifold.atlas ∧
    IsSmoothMap R S (bundleProjection D) ∧
    (Nonempty F → Function.Surjective (bundleProjection D)) ∧
    (∀ i j (b : (U i ∩ U j : Set B)) z,
      includeProduct D i (⟨b, b.property.1⟩, z) =
        includeProduct D j (⟨b, b.property.2⟩, D.change i j b z)) ∧
    ∀ i, IsOpen (bundleProjection D ⁻¹' U i) ∧
      (∃ e : (U i × F) ≃ₜ (bundleProjection D ⁻¹' U i : Set (TotalSpace D)),
        ∀ x, (e x).val = includeProduct D i x) ∧
      (IsEmpty (U i × F) ∨ SmoothProductChart D P R i)

/-- Gluing on the quotient for an ordinary smooth product with smooth base
projection. Either factor may supply the product's ordinary boundary. -/
def exists_smoothFiberBundle_of_productType : Prop :=
  ∀ {n m : ℕ} {a b k : ModelKind} {B : Type u} {F : Type v} {ι : Type w}
    [TopologicalSpace B] [TopologicalSpace F]
    (S : SmoothManifold n a B) (T : SmoothManifold m b F)
    {U : ι → Set B} (D : TransitionData U F),
    (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
    ∀ P : SmoothManifold (n + m) k (B × F),
    IsSmoothMap P S Prod.fst → HasSmoothTransitions T D P →
    HasSmoothBundleRealization S D P

/-- For a boundaryless base, the gluing applies to the ordinary product with
any ordinary smooth fiber, including one with intrinsic boundary. -/
def exists_smoothFiberBundle_leftBoundarylessType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {B : Type u} {F : Type v} {ι : Type w}
    [TopologicalSpace B] [TopologicalSpace F]
    (S : SmoothManifold n a B) (T : SmoothManifold m b F),
    intrinsicBoundary S = ∅ →
    ∃ P : SmoothManifold (n + m) (productKind m b n .euclidean) (B × F),
      ProductMapProperty.{u,v,w} S T P ∧
      ∀ {U : ι → Set B} (D : TransitionData U F),
        (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
        HasSmoothTransitions T D P → HasSmoothBundleRealization S D P

def exists_smoothFiberBundleType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {B : Type u} {F : Type v} {ι : Type w}
    [TopologicalSpace B] [TopologicalSpace F]
    (S : SmoothManifold n a B) (T : SmoothManifold m b F),
    intrinsicBoundary T = ∅ →
    ∀ {U : ι → Set B} (D : TransitionData U F),
    (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
    ∀ P : SmoothManifold (n + m) (productKind n a m .euclidean) (B × F),
    IsProductPresentation S T P → HasSmoothTransitions T D P →
    HasSmoothBundleRealization S D P

end Specs.Geo06.SmoothFiberBundleGluing
