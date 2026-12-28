import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DFrameInterior

noncomputable section
namespace JointTopology.ProductChart
open SmoothManifolds ModelData PairData DiskCollar DiskFill FrameBoundary Set Filter Topology RegularLevelData
open scoped ContDiff

abbrev N (d : ℕ) := Fin d → ℝ
abbrev Box (d : ℕ) := Plane × N d × N d
abbrev Row (d : ℕ) := ℝ × N d
variable {d : ℕ} {M : Type} [TopologicalSpace M]

def first (z : Row d) : Box d := (alpha z.1,z.2,0)
def second (z : Row d) : Box d := (beta z.1,0,z.2)
def left (z : Box d) : Row d := (z.1.1,z.2.1)
def right (z : Box d) : Row d := (z.1.1,z.2.2)

def graph (f : M → W d) (a : ℝ → M) (Φ : Box d → W d)
    (V : Set (Box d)) (P : Row d → Box d) (π : Box d → Row d) : Prop :=
  ∃ (O : Set M) (R : Set (Row d)) (G : Row d → Box d),
    IsOpen O ∧ MapsTo a (Icc 0 1) O ∧ IsOpen R ∧ ContDiffOn ℝ ∞ G R ∧
    MapsTo G R V ∧ LeftInvOn π G R ∧
    Φ '' (G '' R) = f '' O ∧ InjOn f O ∧
    (∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), (t,0) ∈ R ∧ G (t,0) = P (t,0) ∧
      fderiv ℝ G (t,0) = fderiv ℝ P (t,0)) ∧
    ∀ r : ℝ, r = 0 ∨ r = 1 → G =ᶠ[𝓝 (r,0)] P

def signedCorner (f : M → W d) (a b : ℝ → M) (Φ : Box d → W d) (r : ℝ) : Prop :=
  ∃ X Y : OpenPartialHomeomorph (Row d) M,
    (r,0) ∈ X.source ∧ (r,0) ∈ Y.source ∧
    (∀ᶠ t in 𝓝 r, X (t,0) = a t ∧ Y (t,0) = b t) ∧
    ∃ ε δ : N d, (∀ i, ε i = 1 ∨ ε i = -1) ∧ (∀ i, δ i = 1 ∨ δ i = -1) ∧
    ∀ᶠ z : Box d in 𝓝 ((r,r),0),
      Φ (planar r z.1,z.2) =
        f (X (z.1.1, ε * z.2.1)) + f (Y (z.1.2, δ * z.2.2)) - f (a r)

def chartType : Prop :=
  ∀ {d : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
    {S : Manifold (d+1) a M} {L : Axis} {T : Ambient (d+1)},
    IsClosedManifold S → 2 ≤ d → HasStandardEuclideanChart L →
    HasStandardEuclideanChart T → ∀ {f : M → W d}, IsSmoothImmersion S T f →
    ∀ {g h : SmoothMaps L S}, IsSmoothImmersion L S g.val → IsSmoothImmersion L S h.val →
    ∀ {U : Set Plane} {ψ : Plane → W d} {A B : Plane → Columns d},
    Collar T f g h U ψ → lens ⊆ U → ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ B U →
    (∀ p ∈ U, LinearIndependent ℝ (normalMap ψ p ∘ Sum.elim (A p) (B p))) →
    along T f g alpha ψ A → along T f h beta ψ B →
    (∀ r : ℝ, r = 0 ∨ r = 1 → cornerFrames f g h ψ A B r) →
    ∃ (D : Set Plane) (ρ : ℝ) (Φ : Box d → W d) (J : W d → Box d),
      IsOpen D ∧ lens ⊆ D ∧ D ⊆ U ∧ 0 < ρ ∧
      let V := D ×ˢ Metric.ball (0 : N d × N d) ρ
      ContDiffOn ℝ ∞ Φ V ∧ IsOpen (Φ '' V) ∧ LeftInvOn J Φ V ∧ ContDiffOn ℝ ∞ J (Φ '' V) ∧
      (∀ p ∈ D, Φ (p,0) = ψ p ∧ ∀ i,
        fderiv ℝ Φ (p,0) (0,Pi.single i 1,0) = A p i ∧
        fderiv ℝ Φ (p,0) (0,0,Pi.single i 1) = B p i) ∧
      (∀ r : ℝ, r = 0 ∨ r = 1 → signedCorner f (arc g) (arc h) Φ r) ∧
      graph f (arc g) Φ V first left ∧ graph f (arc h) Φ V second right
end JointTopology.ProductChart
