import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDoubles
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMovePoints
namespace JointTopology.CancelFrame
open SmoothManifolds ModelData DoubleData BundleDefs Filter Topology Set
universe u
variable {m : ℕ} {k l : ModelKind} {M N : Type u} [TopologicalSpace M]
    [TopologicalSpace N] {S : Manifold m k M} {T : Manifold (m+m) l N} {f : M → N}
    {B : NormalBundle S T f} {t : DetData.SmoothOrientation T}
    {σ τ : NormalSection B} {x : M} {s : ℝ}

/-- Local data for a replacement. Values of the candidate away from U
are irrelevant, even on the boundary. -/
def Patch (σ : NormalSection B) (U : Set M) : Prop :=
  letI := B.ambientRealization.space.topology
  letI := B.pullback.space.topology
  letI := B.quotient.topology
  ∃ w : ∀ y, NormalFiber B y,
    (∀ i, BundleData.SmoothOnBase S
      (fun y => (B.quotient.bundle.trivialization i ⟨y, w y⟩).2)
      (B.quotient.bundle.baseSet i ∩ U)) ∧
    (∀ y ∈ U, w y ≠ 0) ∧
    ∀ y ∉ U, ∀ᶠ z in 𝓝 y, z ∈ U → w z = σ.val z

noncomputable def radius (c : ModelChart m .euclidean M) (a : M)
    (z : ModelSpace m .euclidean) : ℝ :=
  let e := (EuclideanSpace.equiv (Fin m) ℝ).symm
  dist (e z.val) (e (c a).val)

def region (c : ModelChart m .euclidean M) (h : M → M) (a : M) (r : ℝ) :=
  {y | h y ∈ c.source ∧ radius c a (c (h y)) < r}

def frameType : Prop :=
  ∀ {m : ℕ} {k l : ModelKind} {M N : Type u} [TopologicalSpace M]
    [TopologicalSpace N] {S : Manifold m k M} {T : Manifold (m+m) l N} {f : M → N},
    2 ≤ m → ∀ (B : NormalBundle S T f) (t : DetData.SmoothOrientation T)
    (σ : NormalSection B) (a b : M), a ≠ b → ∀ s : ℝ, HasZeroSign B t σ a s →
    HasZeroSign B t σ b (-s) →
    ∀ E : Manifold m .euclidean M, IsSmooth S E id → IsSmooth E S id →
    ∀ c ∈ E.smoothStructure.val, ∀ h : M → M, IsDiffeomorphism S S h →
    ∀ r : ℝ, 0 < r → h a = a → a ∈ c.source → h b ∈ c.source →
    radius c a (c (h b)) < r →
    (∀ z, radius c a z ≤ r → z ∈ c.target ∧
      ∀ x, σ.val x = 0 → x ≠ a → x ≠ b → h x ≠ c.symm z) →
    let V := EuclideanSpace ℝ (Fin m)
    ∃ (g : V → V) (p q : V), p ≠ q ∧ ‖p‖ < 1 ∧ ‖q‖ < 1 ∧
      (∀ x, ‖x‖ ≤ 1 → ContDiffAt ℝ (⊤ : ℕ∞) g x) ∧
      (∀ x, ‖x‖ ≤ 1 → (g x = 0 ↔ x = p ∨ x = q)) ∧
      Function.Bijective (fderiv ℝ g p) ∧ Function.Bijective (fderiv ℝ g q) ∧
      Real.sign (LinearMap.det (fderiv ℝ g p).toLinearMap) =
        -Real.sign (LinearMap.det (fderiv ℝ g q).toLinearMap) ∧
      ∀ (G : V → V), (∀ x, ‖x‖ < 1 → ContDiffAt ℝ (⊤ : ℕ∞) G x) →
        (∀ x, ‖x‖ < 1 → G x ≠ 0) →
        ∀ ρ : ℝ, 0 < ρ → ρ < 1 → (∀ x, ρ < ‖x‖ → ‖x‖ < 1 → G x = g x) →
        Patch σ (region c h a r)

end JointTopology.CancelFrame
