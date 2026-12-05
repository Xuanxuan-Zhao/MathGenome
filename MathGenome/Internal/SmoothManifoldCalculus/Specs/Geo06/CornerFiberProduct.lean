import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerTransverseInverseImage

namespace Specs.Geo06.CornerFiberProduct

open Set
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
open _root_.SmoothManifolds.CornerData _root_.SmoothManifolds.CornerProductData
open _root_.SmoothManifolds.FiniteRegularityData
open Specs.Geo06.CornerManifolds
open Specs.Geo06.CornerDepth (depth Stratum IsStratumChart)
open Specs.Geo06.CornerTransverseInverseImage

universe u v w t

/-- The exact pullback set. Its subtype has the topology induced from the product. -/
def fiberProduct {M : Type u} {N : Type v} {P : Type w} (f : M → P) (g : N → P) :
    Set (M × N) := {z | f z.1 = g z.2}

/-- The derivative images of the restrictions to the two actual depth strata
span the common target tangent space, in a chart at the common value. -/
def StratumwiseMatching {m n p : ℕ} {M : Type u} {N : Type v} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    (A : Set (CornerChart m M)) (B : Set (CornerChart n N))
    (D : Set (ModelChart p .euclidean P)) (f : M → P) (g : N → P) : Prop :=
  ∀ j k (x : Stratum A j) (y : Stratum B k), f x.val = g y.val →
    ∀ (a : CornerChart (m - j) (Stratum A j)), IsStratumChart A j a → x ∈ a.2.source →
    ∀ (b : CornerChart (n - k) (Stratum B k)), IsStratumChart B k b → y ∈ b.2.source →
    ∀ d ∈ D, f x.val ∈ d.source →
      LinearMap.range (ordinaryChartDerivative a d (f ∘ Subtype.val) x).toLinearMap ⊔
      LinearMap.range (ordinaryChartDerivative b d (g ∘ Subtype.val) y).toLinearMap = ⊤

/-- Full tangent spaces in the two factors and in the fiber product. The
inclusion into the direct sum is given by the derivatives of the projections. -/
def HasFiberProductTangent {m n p q : ℕ} {M : Type u} {N : Type v} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    (A : Set (CornerChart m M)) (B : Set (CornerChart n N))
    (D : Set (ModelChart p .euclidean P)) (f : M → P) (g : N → P)
    (E : Set (CornerChart q (fiberProduct f g))) : Prop :=
  ∀ (z : fiberProduct f g) (G : FiberModel D (f z.val.1)),
    letI := G.group
    letI := G.module
    ∃ (L : tangentFiber A z.val.1 →ₗ[ℝ] CoordinateTangent D (f z.val.1))
      (R : tangentFiber B z.val.2 →ₗ[ℝ] CoordinateTangent D (f z.val.1))
      (I : tangentFiber E z →ₗ[ℝ] (tangentFiber A z.val.1 × tangentFiber B z.val.2)),
      (∀ a : CornerChartAt A z.val.1, ∀ (d) (hdD : d ∈ D), ∀ hd : f z.val.1 ∈ d.source,
        ∀ v : tangentFiber A z.val.1,
          G.coordinates d hdD hd (L v) =
            ordinaryChartDerivative a.val d f z.val.1 (v.val a)) ∧
      (∀ b : CornerChartAt B z.val.2, ∀ (d) (hdD : d ∈ D), ∀ hd : f z.val.1 ∈ d.source,
        ∀ v : tangentFiber B z.val.2,
          G.coordinates d hdD hd (R v) =
            ordinaryChartDerivative b.val d g z.val.2 (v.val b)) ∧
      (∀ e : CornerChartAt E z, ∀ a : CornerChartAt A z.val.1, ∀ v : tangentFiber E z,
        (I v).1.val a = cornerChartDerivative e.val a.val
          (fun z : fiberProduct f g => z.val.1) z (v.val e)) ∧
      (∀ e : CornerChartAt E z, ∀ b : CornerChartAt B z.val.2, ∀ v : tangentFiber E z,
        (I v).2.val b = cornerChartDerivative e.val b.val
          (fun z : fiberProduct f g => z.val.2) z (v.val e)) ∧
      Function.Injective I ∧
      LinearMap.range I = LinearMap.ker
        (L.comp (LinearMap.fst ℝ (tangentFiber A z.val.1) (tangentFiber B z.val.2)) -
          R.comp (LinearMap.snd ℝ (tangentFiber A z.val.1) (tangentFiber B z.val.2)))

/-- The part over the two specified strata, with its subspace topology in Q. -/
def piece {m n : ℕ} {M : Type u} {N : Type v} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] {f : M → P} {g : N → P}
    (A : Set (CornerChart m M)) (B : Set (CornerChart n N)) (j k : ℕ) :
    Set (fiberProduct f g) :=
  {z | depth A z.val.1 = j ∧ depth B z.val.2 = k}

/-- The piece is open in the corresponding stratum of Q, with the smooth
structure obtained by restricting that stratum's induced charts. -/
def HasInducedPieceAtlas {m n q : ℕ} {M : Type u} {N : Type v} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] {f : M → P} {g : N → P}
    (A : Set (CornerChart m M)) (B : Set (CornerChart n N))
    (E : Set (CornerChart q (fiberProduct f g))) (j k : ℕ) : Prop :=
  let W := piece (f := f) (g := g) A B j k
  let d := q - (j + k)
  ∃ i : W → Stratum E (j + k), (∀ z, (i z).val = z.val) ∧ Topology.IsOpenEmbedding i ∧
    ∃ S : CornerManifoldAt ⊤ d W,
      ∃ C : Set (CornerChart d W), IsCornerAtlas ⊤ C ∧ S.atlas = maximalExtensionAt ⊤ C ∧
        (∀ c ∈ C, c.1 = 0 ∧ ∃ b : CornerChart d (Stratum E (j + k)),
          IsStratumChart E (j + k) b ∧ c.2.source = i ⁻¹' b.2.source ∧
          ∀ z ∈ c.2.source, (c.2 z).val = (b.2 (i z)).val)

def fiber_productType : Prop :=
  ∀ {m n p : ℕ} {M : Type u} {N : Type v} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    [T2Space P] [SecondCountableTopology P]
    (S : CornerManifold m M) (T : CornerManifold n N)
    {D : Set (ModelChart p .euclidean P)}, IsContDiffAtlas ⊤ D →
    ∀ (f : M → P) (g : N → P),
      CornerOrdinaryContDiff ⊤ S.atlas D f → CornerOrdinaryContDiff ⊤ T.atlas D g →
      StratumwiseMatching S.atlas T.atlas D f g →
    ∀ (C : ProductCoordinateFamily m n), (∀ a b, Nonempty (ProductLabels (C a b))) →
    ∃ E : EmbeddedCornerSubset ⊤ (cornerMaximalExtension (productAtlas C S.atlas T.atlas))
        (fiberProduct f g) (m + n - p),
      (∀ z : fiberProduct f g, p + depth S.atlas z.val.1 + depth T.atlas z.val.2 ≤ m + n) ∧
      CornerMapContDiffIn ⊤ E.manifold.atlas S.atlas (fun z => z.val.1) ∧
      CornerMapContDiffIn ⊤ E.manifold.atlas T.atlas (fun z => z.val.2) ∧
      (∀ {r : ℕ} {X : Type t} [TopologicalSpace X] (X' : CornerManifold r X)
        (a : X → M) (b : X → N),
        CornerMapContDiffIn ⊤ X'.atlas S.atlas a →
        CornerMapContDiffIn ⊤ X'.atlas T.atlas b →
        f ∘ a = g ∘ b →
        ∃! h : X → fiberProduct f g,
          CornerMapContDiffIn ⊤ X'.atlas E.manifold.atlas h ∧
          (∀ x, (h x).val.1 = a x ∧ (h x).val.2 = b x)) ∧
      HasFiberProductTangent S.atlas T.atlas D f g E.manifold.atlas ∧
      (∀ z : fiberProduct f g, depth E.manifold.atlas z =
        depth S.atlas z.val.1 + depth T.atlas z.val.2) ∧
      (∀ j k, HasInducedPieceAtlas S.atlas T.atlas E.manifold.atlas j k)

end Specs.Geo06.CornerFiberProduct
