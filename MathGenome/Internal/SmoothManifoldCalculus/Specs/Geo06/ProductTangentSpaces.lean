import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OpenSubmanifoldsAndProducts
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentDifferential

/-! Tangent spaces and derivatives for the ordinary products of GEO-06 C01.05. -/
namespace Specs.Geo06.ProductTangentSpaces

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.ProductData _root_.SmoothManifolds.TangentData
open Specs.Geo06.OpenSubmanifoldsAndProducts (PreservesFirstNormal ProductMapProperty)
open Specs.Geo06.TangentDifferential (differentialValue)
open Set

universe u

/-- A product from either of the ordinary constructions in C01.05.
The smooth map property is stated on the original factor structures, even when
the generating charts use smoothly equivalent Euclidean representations. -/
def IsOrdinaryProduct {n m : ℕ} {a b k : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (P : SmoothManifold (n + m) k (M × N)) : Prop :=
  ProductMapProperty.{u,u,u} S T P ∧
    ((intrinsicBoundary T = ∅ ∧ k = productKind n a m .euclidean ∧
      ∃ F : SmoothManifold m .euclidean N,
        IsSmoothMap T F id ∧ IsSmoothMap F T id ∧
        ∃ C : ProductCoordinates n a m .euclidean k,
          P.topologicalManifold.atlas =
            productAtlas C S.smoothStructure.val F.smoothStructure.val ∧
          P.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
            (productAtlas C S.smoothStructure.val F.smoothStructure.val) ∧
          PreservesFirstNormal C) ∨
    (intrinsicBoundary S = ∅ ∧ intrinsicBoundary T = ∅ ∧ k = .euclidean ∧
      ∃ E : SmoothManifold n .euclidean M, ∃ F : SmoothManifold m .euclidean N,
        IsSmoothMap S E id ∧ IsSmoothMap E S id ∧
        IsSmoothMap T F id ∧ IsSmoothMap F T id ∧
        ∃ C : ProductCoordinates n .euclidean m .euclidean k,
          P.topologicalManifold.atlas =
            productAtlas C E.smoothStructure.val F.smoothStructure.val ∧
          P.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
            (productAtlas C E.smoothStructure.val F.smoothStructure.val)))

/-- The two projection derivatives give the linear equivalence with the
finite direct sum, represented by the binary product of the tangent spaces. -/
def differential_productType : Prop :=
  ∀ {n m : ℕ} {a b k : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (P : SmoothManifold (n + m) k (M × N)) (hP : IsOrdinaryProduct S T P)
    (p : M × N),
    ∃ E : TangentSpace P p ≃ₗ[ℝ] (TangentSpace S p.1 × TangentSpace T p.2),
      E.toLinearMap =
        (differentialValue P S Prod.fst hP.1.1 p).prod
          (differentialValue P T Prod.snd hP.1.2.1 p)

/-- In the identification by the projection derivatives, the derivative of
the smooth pairing is the pair of the component derivatives. -/
def differential_pairType : Prop :=
  ∀ {n m l : ℕ} {a b c k : ModelKind} {M N Q : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Q]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (U : SmoothManifold l c Q) (P : SmoothManifold (n + m) k (M × N))
    (hP : IsOrdinaryProduct S T P)
    (f : Q → M) (g : Q → N) (hf : IsSmoothMap U S f) (hg : IsSmoothMap U T g),
    ∃ hfg : IsSmoothMap U P (fun x => (f x, g x)),
      ∀ p : Q,
        ((differentialValue P S Prod.fst hP.1.1 (f p, g p)).prod
          (differentialValue P T Prod.snd hP.1.2.1 (f p, g p))).comp
            (differentialValue U P (fun x => (f x, g x)) hfg p) =
          (differentialValue U S f hf p).prod (differentialValue U T g hg p)

end Specs.Geo06.ProductTangentSpaces
