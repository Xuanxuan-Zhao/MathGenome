import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Collapse

noncomputable section
open Set Topology
open scoped OnePoint unitInterval
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapClassData
open SmoothManifolds.EuclideanTubularData SmoothManifolds.EmbeddedData
namespace IndexGeometry.TOP05.DiagonalSpec
open CollapseSpec

/-- Compactification model for smash. For compact M its compactification
is M with a disjoint base point. -/
def pair {X Y : Type} (p : OnePoint X × OnePoint Y) : OnePoint (X × Y) :=
  p.1.elim ∞ fun x => p.2.elim ∞ fun y => ↑(x,y)

def smashModel : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y] [T2Space X] [T2Space Y],
    IsQuotientMap (pair (X := X) (Y := Y)) ∧
    (∀ p : OnePoint X × OnePoint Y, pair p = ∞ ↔ p.1 = ∞ ∨ p.2 = ∞) ∧
    ∀ p q : OnePoint X × OnePoint Y, pair p ≠ ∞ → pair p = pair q → p = q

variable {n q : ℕ} {M : Type} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (j : M → Euclidean q)

def radial (b : ℝ) (z : Euclidean q) := (1 + b * ‖z‖)⁻¹ • z

/-- In the twisted total space the finite tube is obtained by pulling
the graph tube back through the embedding tube on the second factor. -/
structure Tubes where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b
  emb : IsOpenEmbedding (addTube S j a)
  k : M × Euclidean q → M × NormalTotal S j
  diag : IsOpenEmbedding k
  zero : ∀ x, k (x,0) = (x,normalZero S j x)
  square : ∀ x z, Prod.map id (addTube S j a) (k (x,z)) = (x,j x + radial b z)

variable {S j}
def coev (D : Tubes S j) (p : OnePoint (Euclidean q)) :=
  OnePoint.map (fun v : NormalTotal S j => (v,v.val.1)) (collapse (addTube S j D.a) p)

def evalMap (D : Tubes S j) :=
  OnePoint.map Prod.snd ∘ collapse D.k

def triangle (D : Tubes S j) (p : OnePoint (M × Euclidean q)) :
    OnePoint (Euclidean q × M) :=
  p.elim ∞ fun xz => (coev D ↑xz.2).elim ∞ fun vy =>
    pair (evalMap D ↑(xz.1,vy.1),↑vy.2)

/-- Velocities of base curves are expressed in ambient coordinates
via the embedding. The inverse tube coordinate differentiates to
dφ(u₂) - dφ(u₁) + w. -/
def normalSign (D : Tubes S j) : Prop :=
  ∀ (x : ℝ → M) (v : ℝ → NormalTotal S j) (z : ℝ → Euclidean q)
    (u₁ u₂ w : Euclidean q), z 0 = 0 → v 0 = normalZero S j (x 0) →
    (∀ᶠ t in 𝓝 (0 : ℝ), D.k (x t,z t) = (x t,v t)) →
    HasDerivAt (j ∘ x) u₁ 0 → HasDerivAt (fun t => j (v t).val.1) u₂ 0 →
    HasDerivAt (fun t => (v t).val.2) w 0 →
    HasDerivAt z (u₂ - u₁ + w) 0

def firstTriangle : Prop :=
  ∀ {n q : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]
    (S : SmoothManifold n .euclidean M)
    (T : SmoothManifold q .euclidean (Euclidean q)),
    euclideanChart q ∈ T.smoothStructure.val →
    ∀ j : M → Euclidean q, IsSmoothEmbedding S T j →
    ∃ D : Tubes S j, normalSign D ∧ Continuous (coev D) ∧ Continuous (evalMap D) ∧
      coev D ∞ = ∞ ∧ evalMap D ∞ = ∞ ∧
      ∃ F G : C(OnePoint (M × Euclidean q),OnePoint (Euclidean q × M)),
        ⇑F = triangle D ∧ ⇑G = OnePoint.map Prod.swap ∧ F.HomotopicRel G {∞}

end IndexGeometry.TOP05.DiagonalSpec
