import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Extrinsic

noncomputable section
open scoped Manifold ContDiff
open Set IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry
open IndexGeometry.GEO12.MapEnergy IndexGeometry.GEO12.Extrinsic
namespace Specs.IndexGeometry.GEO12.LocalMapHeat

def existence : Prop :=
  ∀ (M N : Manifold), Closed M → Closed N →
  ∀ (g : RiemannianMetric M) (h : RiemannianMetric N) (s : ℝ) (u : M → N),
    Smooth M N u → ∃ b : ℝ, s < b ∧ ∃ F : ℝ → M → N,
      F s = u ∧ heatFlow g h (Icc s b) F

def uniqueness : Prop :=
  ∀ (M N : Manifold), Closed M → Closed N →
  ∀ (g : RiemannianMetric M) (h : RiemannianMetric N) (I : Set ℝ) (s : ℝ),
    I.OrdConnected → IsLeast I s → ∀ F G : ℝ → M → N,
    heatFlow g h I F → heatFlow g h I G → F s = G s → EqOn F G I

/-- Extend the embedding Hessian by applying the differential of the
tube retraction to each input, expressed via the projected slice. -/
def preservation : Prop :=
  ∀ (M N : Manifold), Closed M → Closed N →
  ∀ (g : RiemannianMetric M) (h : RiemannianMetric N)
    (n : ℕ) (e : N → Ambient n), ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e →
    Topology.IsEmbedding e → (∀ y, Function.Injective (mfderiv N.model 𝓘(ℝ, Ambient n) e y)) →
  ∀ (W : Set (Ambient n)) (P : Ambient n → N), IsOpen W → range e ⊆ W →
    ContMDiffOn 𝓘(ℝ, Ambient n) N.model ∞ P W →
    (∀ z ∈ W, ∀ y, ‖z - e (P z)‖ ≤ ‖z - e y‖) →
  ∀ (s b : ℝ), s < b → ∀ U : ℝ → M → Ambient n,
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Ambient n) ∞
      (Function.uncurry U) (Icc s b ×ˢ univ) →
    (∀ t ∈ Icc s b, ∀ x, U t x ∈ W) →
    let F := fun t => P ∘ U t
    let q := fun t x => ‖U t x - e (F t x)‖ ^ 2
    (∀ t ∈ Icc s b, ∀ x,
      mvfderivWithin 𝓘(ℝ, ℝ) (fun r => U r x) (Icc s b) t (1 : ℝ) =
      vectorLaplacian g (U t) x - contract g x (fun v w =>
        hessian h e (F t x) (differential (F t) x v) (differential (F t) x w))) →
    (∀ t ∈ Icc s b, ∀ x, derivWithin (fun r => q r x) (Icc s b) t -
      laplacian g (q t) x ≤ 0 * q t x) ∧
    ((∀ x, U s x ∈ range e) → ∀ t ∈ Icc s b, U t = e ∘ F t)

end Specs.IndexGeometry.GEO12.LocalMapHeat
