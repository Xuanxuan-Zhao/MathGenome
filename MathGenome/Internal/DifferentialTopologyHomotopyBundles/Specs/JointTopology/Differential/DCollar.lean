import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch06.Collar

namespace JointTopology.CollarContracts
open HandleData SmoothManifolds BoundaryOrientationData Set
universe u

def allDimensionsType : Prop :=
  ∀ {m : ℕ} (W : Body.{u} m), Nonempty (CollarData.SmoothCollar W.smooth)

def fullType : Prop :=
  ∀ {n : ℕ} (W : Body.{u} (n+1)),
    ∃ B : Manifold n .euclidean (boundary W.smooth), IsNaturalBoundary W.smooth B ∧
      ∃ J : Collar B W Subtype.val, J.width = 1

def restrictType : Prop :=
  ∀ {n : ℕ} {W : Body.{u} (n+1)} {B : Manifold n .euclidean (boundary W.smooth)}
    (J : Collar B W Subtype.val) (X : Body.{u} n) (f : X.X → boundary W.smooth),
    IsSmoothEmbedding X.smooth B f → IsOpen (range f) →
    ∃ K : Collar X.smooth W (Subtype.val ∘ f), K.width = J.width ∧
      range K.j = J.j '' (range f ×ˢ univ) ∧
      ∀ (p : X.X × Ico (0 : ℝ) K.width) (q : Ico (0 : ℝ) J.width), q.val = p.2.val → K.j p = J.j (f p.1, q)

def disjointType : Prop :=
  ∀ {n : ℕ} {W : Body.{u} (n+1)} {A B : Closed.{u} n}
    (F : Face W A) (G : Face W B), Disjoint (range F.incl) (range G.incl) →
    ∃ J : Collar A.smooth W F.map, ∃ K : Collar B.smooth W G.map,
      J.width = 1 ∧ K.width = 1 ∧ Disjoint (range J.j) (range K.j)

/-- a = 1 restricts without changing the germ. a = width/e rescales. -/
def scaleType : Prop :=
  ∀ {n : ℕ} {W : Body.{u} (n+1)} {X : Body.{u} n} {i : X.X → W.X}
    (J : Collar X.smooth W i) (e a : ℝ), 0 < e → 0 < a → a * e ≤ J.width →
    ∃ K : Collar X.smooth W i, K.width = e ∧
      ∀ (p : X.X × Ico (0 : ℝ) K.width), ∃ q : Ico (0 : ℝ) J.width, q.val = a * p.2.val ∧ K.j p = J.j (p.1, q)

end JointTopology.CollarContracts
