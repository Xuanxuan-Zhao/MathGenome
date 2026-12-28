import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BConnectionCharts
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGroupODE
open scoped Manifold ContDiff Topology
open Set SmoothManifolds SmoothManifolds.ModelData Specs.Geo0702.Core.Principal
namespace JointTopology.Bundles.BParallel
noncomputable section
universe u
abbrev Time := ULift.{u} ℝ

/-- The ordinary real line in the universe of the bundle. -/
structure Line where
  T : Manifold 1 .euclidean Time.{u}
  coord : Time.{u} ≃L[ℝ] ModelData.Euclidean 1
  matchAtlas : GeoEleven.GenomeAtlas.Matches coord T

/-- Finite subdivision, allowing the trivial path. -/
inductive Pieces (R : ℝ → ℝ → Prop) : ℝ → ℝ → Prop
  | point (t) : Pieces R t t
  | single {a b} : a < b → R a b → Pieces R a b
  | join {a b c} : Pieces R a b → Pieces R b c → Pieces R a c

variable {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G]
  [Group G] [TopologicalSpace P] {S : Manifold n .euclidean M}
  {L : Manifold d .euclidean G} {H : LieStructure L}
  (D : Line.{u}) (B : SmoothPrincipalBundle S L H P) (conn : PrincipalConnection B)

def PathOn (S : Manifold n .euclidean M) (x : ℝ → M) :=
  Pieces fun a b => ∃ f : Time → M, IsSmooth D.T S f ∧ EqOn x (fun t => f ⟨t⟩) (Icc a b)

/-- On each closed piece use a smooth extension. The pullback of the
connection vanishes on the interior, hence also at both one-sided limits. -/
def Horizontal (y : ℝ → P) :=
  Pieces fun a b => ∃ f : Time → P, ∃ hf : IsSmooth D.T B.totalManifold f,
    EqOn y (fun t => f ⟨t⟩) (Icc a b) ∧
    ∀ t ∈ Ioo a b, ∀ v, principalOneForm B conn.form (f ⟨t⟩)
      (differential D.T B.totalManifold f hf ⟨t⟩ v) = 0

def Lift (x : ℝ → M) (y : ℝ → P) (a b : ℝ) : Prop :=
  Horizontal D B conn y a b ∧ EqOn (B.proj ∘ y) x (Icc a b)

def Transport (x : ℝ → M) (a b : ℝ) (p q : P) : Prop :=
  ∃ y, Lift D B conn x y a b ∧ y a = p ∧ y b = q

def lineType : Prop := Nonempty Line.{u}

def parallelType : Prop :=
  ∀ {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G]
    [Group G] [TopologicalSpace P] {S : Manifold n .euclidean M}
    {L : Manifold d .euclidean G} {H : LieStructure L}
    (D : Line.{u}) (B : SmoothPrincipalBundle S L H P) (conn : PrincipalConnection B),
  (∀ x a b, PathOn D S x a b → ∀ p, B.proj p = x a →
    ∃ y, Lift D B conn x y a b ∧ y a = p ∧
      ∀ z, Lift D B conn x z a b → z a = p → EqOn z y (Icc a b)) ∧
  (∀ x y a b, Lift D B conn x y a b → ∀ g,
    Lift D B conn x (fun t => B.action.act (y t) g) a b) ∧
  -- In arbitrary orbit coordinates in the two fibers, the graph is smooth.
  (∀ x a b, PathOn D S x a b → ∀ p q, B.proj p = x a → B.proj q = x b →
    ∃ F : G → G, IsSmooth L L F ∧ ∀ g h,
      Transport D B conn x a b (B.action.act p g) (B.action.act q h) ↔ F g = h) ∧
  (∀ x a b p q, Transport D B conn x a b p q ↔
    Transport D B conn (fun t => x (a+b-t)) a b q p) ∧
  (∀ x a b c, a ≤ b → b ≤ c → ∀ p r, Transport D B conn x a c p r ↔
    ∃ q, Transport D B conn x a b p q ∧ Transport D B conn x b c q r)

end
end JointTopology.Bundles.BParallel
