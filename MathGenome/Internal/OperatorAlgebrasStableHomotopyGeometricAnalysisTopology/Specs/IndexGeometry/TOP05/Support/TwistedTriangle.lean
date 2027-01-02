import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Diagonal

noncomputable section
open Set Topology
open scoped OnePoint unitInterval
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapClassData
open SmoothManifolds.EuclideanTubularData SmoothManifolds.EmbeddedData
namespace IndexGeometry.TOP05.TwistedSpec
open CollapseSpec DiagonalSpec
variable {n q : ℕ} {M : Type} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {j : M → Euclidean q}

def composite (D : Tubes S j) (p : OnePoint (Euclidean q × NormalTotal S j)) :
    OnePoint (NormalTotal S j × Euclidean q) :=
  p.elim ∞ fun zw => (coev D ↑zw.1).elim ∞ fun vx =>
    pair (↑vx.1,evalMap D ↑(vx.2,zw.2))

def secondTriangle : Prop :=
  ∀ {n q : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]
    {S : SmoothManifold n .euclidean M} {j : M → Euclidean q}
    (D : Tubes S j), Continuous j →
    ∃ F G : C(OnePoint (Euclidean q × NormalTotal S j),OnePoint (NormalTotal S j × Euclidean q)),
      ⇑F = composite D ∧ ⇑G = OnePoint.map (fun p => (p.2,-p.1)) ∧ F.HomotopicRel G {∞}

/-- The two input curves are in the embedding and diagonal tubes.
The graph velocity η splits as tangent difference plus first normal. -/
def reversedSign : Prop :=
  ∀ {n q : ℕ} {M : Type} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {j : M → Euclidean q}
    (D : Tubes S j) (v w : ℝ → NormalTotal S j) (z : ℝ → Euclidean q)
    (u₁ u₂ V W : Euclidean q),
    v 0 = normalZero S j (v 0).val.1 → w 0 = normalZero S j (v 0).val.1 →
    z 0 = 0 → (∀ᶠ t in 𝓝 (0 : ℝ), D.k ((v t).val.1,z t) = ((v t).val.1,w t)) →
    HasDerivAt (fun t => j (v t).val.1) u₁ 0 → HasDerivAt (fun t => j (w t).val.1) u₂ 0 →
    HasDerivAt (fun t => (v t).val.2) V 0 → HasDerivAt (fun t => (w t).val.2) W 0 →
    HasDerivAt (fun t => addTube S j D.a (v t) - j (w t).val.1) (u₁ - u₂ + V) 0 ∧
    HasDerivAt z (-(u₁ - u₂) + W) 0

def rot (θ : ℝ) (u v w : Euclidean q) :=
  (Real.cos θ • v + Real.sin θ • w, -u - Real.sin θ • v + Real.cos θ • w)

def rotation : Prop :=
  ∀ {n q : ℕ} {M : Type} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (j : M → Euclidean q),
    Continuous (fun p : ℝ × M × Euclidean q × Euclidean q × Euclidean q =>
      (p.2.1,rot p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) ∧
    ∀ x (u v w : Euclidean q), u ∈ ambientTangent S j x →
      v ∈ normalFiber S j x → w ∈ normalFiber S j x →
      rot 0 u v w = (v,-u+w) ∧ rot (Real.pi/2) u v w = (w,-(u+v)) ∧
      ∀ θ : ℝ, (rot θ u v w).1 ∈ normalFiber S j x ∧
        (rot θ u v w).2 + u ∈ normalFiber S j x ∧
        rot (-θ) 0 (rot θ u v w).1 ((rot θ u v w).2 + u) = (v,w)

end IndexGeometry.TOP05.TwistedSpec
