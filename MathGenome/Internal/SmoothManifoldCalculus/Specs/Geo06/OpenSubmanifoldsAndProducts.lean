import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.IntrinsicBoundary
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Foundations.Products

/-! Open submanifolds and ordinary products (GEO-06 C01.05). -/
namespace Specs.Geo06.OpenSubmanifoldsAndProducts

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.ProductData Set

universe u v w

/-- The product projections and the test for maps into the product, expressed
using the original structures on both factors. -/
def ProductMapProperty {n m l : ℕ} {a b k : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (P : SmoothManifold l k (M × N)) : Prop :=
  IsSmoothMap P S Prod.fst ∧ IsSmoothMap P T Prod.snd ∧
    ∀ {d : ℕ} {c : ModelKind} {X : Type w} [TopologicalSpace X]
      (Q : SmoothManifold d c X) (f : X → M × N),
      IsSmoothMap Q P f ↔
        IsSmoothMap Q S (Prod.fst ∘ f) ∧ IsSmoothMap Q T (Prod.snd ∘ f)

/-- The restricted charts generate the new structure. The boundary formula
uses the subtype inclusion with the inherited topology. -/
def exists_openSubset_smoothManifoldType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (s : Set M) (hs : IsOpen s),
    let A := openSubsetAtlas S.smoothStructure.val s hs
    ∃ R : SmoothManifold n a s,
      R.topologicalManifold.atlas = A ∧
      R.smoothStructure.val = maximalExtension (⊤ : ℕ∞) A ∧
      IsSmoothMap R S Subtype.val ∧
      intrinsicBoundary R = Subtype.val ⁻¹' intrinsicBoundary S

abbrev exists_boundaryless_euclidean_smoothManifoldType :=
  Specs.SmoothManifolds.Foundations.Products.exists_boundaryless_euclidean_smoothManifoldType.{u}

/-- A positive-dimensional constrained first factor contributes the last
coordinate of the product. The zero-dimensional model has no constraint. -/
def PreservesFirstNormal {n m : ℕ} {a k : ModelKind}
    (C : ProductCoordinates n a m .euclidean k) : Prop :=
  a = .halfSpace → ∀ hn : 0 < n, ∀ z,
    C.linearEquiv z ⟨n + m - 1, by omega⟩ = z.1 ⟨n - 1, by omega⟩

/-- The ordinary product with an intrinsically boundaryless second factor.
The Euclidean representation is smoothly equivalent via the identity. -/
def exists_product_rightBoundarylessType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N),
    intrinsicBoundary T = ∅ →
    ∃ E : SmoothManifold m .euclidean N,
      IsSmoothMap T E id ∧ IsSmoothMap E T id ∧
      ∃ C : ProductCoordinates n a m .euclidean (productKind n a m .euclidean),
      let A := productAtlas C S.smoothStructure.val E.smoothStructure.val
      ∃ P : SmoothManifold (n + m) (productKind n a m .euclidean) (M × N),
        P.topologicalManifold.atlas = A ∧
        P.smoothStructure.val = maximalExtension (⊤ : ℕ∞) A ∧
        PreservesFirstNormal C ∧
        intrinsicBoundary P = intrinsicBoundary S ×ˢ (univ : Set N) ∧
        ProductMapProperty.{u,v,w} S T P

/-- When both factors are intrinsically boundaryless the product is Euclidean
modeled and has empty intrinsic boundary. -/
def exists_product_boundarylessType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N),
    intrinsicBoundary S = ∅ → intrinsicBoundary T = ∅ →
    ∃ E : SmoothManifold n .euclidean M, ∃ F : SmoothManifold m .euclidean N,
      IsSmoothMap S E id ∧ IsSmoothMap E S id ∧
      IsSmoothMap T F id ∧ IsSmoothMap F T id ∧
      ∃ C : ProductCoordinates n .euclidean m .euclidean .euclidean,
      let A := productAtlas C E.smoothStructure.val F.smoothStructure.val
      ∃ P : SmoothManifold (n + m) .euclidean (M × N),
        P.topologicalManifold.atlas = A ∧
        P.smoothStructure.val = maximalExtension (⊤ : ℕ∞) A ∧
        intrinsicBoundary P = ∅ ∧
        ProductMapProperty.{u,v,w} S T P

end Specs.Geo06.OpenSubmanifoldsAndProducts
