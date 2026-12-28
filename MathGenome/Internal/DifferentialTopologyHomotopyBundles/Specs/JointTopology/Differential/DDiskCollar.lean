import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DPairArcs

noncomputable section
namespace JointTopology.DiskCollar
open SmoothManifolds ModelData PairData DoubleData Set Filter Topology RegularLevelData
open scoped ContDiff

abbrev Plane := ℝ × ℝ
abbrev World (m : ℕ) := Euclidean (m+m)
abbrev Block (m : ℕ) := ℝ × Euclidean (m-1)
def height (t : ℝ) := t * (t-1)
def alpha (t : ℝ) : Plane := (t,0)
def beta (t : ℝ) : Plane := (t,height t)
def rim := alpha '' Icc 0 1 ∪ beta '' Icc 0 1
def planar (r : ℝ) (p : Plane) := alpha p.1 + beta p.2 - alpha r
def param (t : ℝ) : Line := fun _ => t

variable {m : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
  {S : Manifold m a M} {L : Axis} {T : Ambient m}

def arc (g : SmoothMaps L S) (t : ℝ) := g.val (param t)

def sheetRange (S : Manifold m a M) (T : Ambient m) (f : M → World m)
    (x : M) (K : Submodule ℝ (World m)) : Prop :=
  ∃ c ∈ S.smoothStructure.val, x ∈ c.source ∧
  ∃ d ∈ T.smoothStructure.val, d.source = univ ∧ (∀ y, (d y).val = y) ∧
    K = LinearMap.range (FiniteRegularityData.chartDerivative c d f x).toLinearMap

def clean (T : Ambient m) (f : M → World m) (g : SmoothMaps L S)
    (γ : ℝ → Plane) (ψ : Plane → World m) (t : ℝ) : Prop :=
  ψ (γ t) = f (arc g t) ∧ deriv (f ∘ arc g) t ≠ 0 ∧
  ∃ K, sheetRange S T f (arc g t) K ∧
    LinearMap.range (fderiv ℝ ψ (γ t)).toLinearMap ⊓ K =
      Submodule.span ℝ {deriv (f ∘ arc g) t}

def productMap (f : M → World m) (A B : Block m → M) (z : World m)
    (p : Block m × Block m) := f (A p.1) + f (B p.2) - z

/-- A full local product diffeomorphism by the inverse function theorem.
The two open parametrizations identify actual source neighborhoods. -/
def corner (f : M → World m) (g h : SmoothMaps L S) (ψ : Plane → World m)
    (r : ℝ) : Prop :=
  ∃ A B : OpenPartialHomeomorph (Block m) M,
    (r,0) ∈ A.source ∧ (r,0) ∈ B.source ∧
    (∀ᶠ t in 𝓝 r, A (t,0) = arc g t ∧ B (t,0) = arc h t) ∧
    let F := productMap f A B (f (arc g r))
    (∀ᶠ q in 𝓝 ((r,0),(r,0)), ContDiffAt ℝ ∞ F q) ∧
    Function.Bijective (fderiv ℝ F ((r,0),(r,0))) ∧
    Function.Bijective (fderiv ℝ (planar r) (r,r)) ∧
    ∀ᶠ p : Plane in 𝓝 (r,r), ψ (planar r p) = F ((p.1,0),(p.2,0))

def Collar (T : Ambient m) (f : M → World m) (g h : SmoothMaps L S)
    (U : Set Plane) (ψ : Plane → World m) : Prop :=
  IsOpen U ∧ rim ⊆ U ∧ ContDiffOn ℝ ∞ ψ U ∧
  IsEmbedding (U.domRestrict ψ) ∧ (∀ p ∈ U, Function.Injective (fderiv ℝ ψ p)) ∧
  (∀ t, alpha t ∈ U → clean T f g alpha ψ t) ∧
  (∀ t, beta t ∈ U → clean T f h beta ψ t) ∧
  (∀ p ∈ U, ∀ x, ψ p = f x →
    (p = alpha p.1 ∧ x = arc g p.1) ∨ (p = beta p.1 ∧ x = arc h p.1)) ∧
  corner f g h ψ 0 ∧ corner f g h ψ 1

def collarType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
    (S : Manifold m a M) (L : Axis) (T : Ambient m),
    IsClosedManifold S → 3 ≤ m → HasStandardEuclideanChart L →
    HasStandardEuclideanChart T → ∀ f : M → World m, IsSmoothImmersion S T f →
    (Bad f).Finite → TripleFree f → (∀ x y, DoublePair f x y → TransverseDouble S T f x y) →
    ∀ g h : SmoothMaps L S, Simple g (Bad f) univ → Simple h (Bad f) univ →
    Apart g h univ → IsSmoothImmersion L S g.val → IsSmoothImmersion L S h.val →
    IsSmoothImmersion L T (f ∘ g.val) → IsSmoothImmersion L T (f ∘ h.val) →
    Function.Injective (f ∘ g.val) → Function.Injective (f ∘ h.val) →
    (∀ x y, f (g.val x) = f (h.val y) ↔ (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1)) →
    ∃ U ψ, Collar T f g h U ψ
end JointTopology.DiskCollar
