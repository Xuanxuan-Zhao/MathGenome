import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DNormalInvariant
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DNormalFrameSign

noncomputable section
namespace JointTopology.NormalIndex
open SmoothManifolds BundleOperationsData SectionData Filter Topology DoubleData
universe u
set_option maxHeartbeats 1000000

def projectedLocalIndexType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold (m+m) .euclidean N), 2 ≤ m →
    ∀ (e : TangentIndex T) (he : e.val.source = Set.univ)
      (o : DetData.SmoothOrientation T) (_ : TangentBundleData.FiberCoordinates T),
    ∃ γ : N → ℝ, (∀ y, γ y = 1 ∨ γ y = -1) ∧ (∀ y, ∀ᶠ z in 𝓝 y, γ z = γ y) ∧
    ∀ (f : M → N), IsSmoothImmersion S T f →
    ∀ (B : BundleDefs.NormalBundle S T f) (p : BundleDefs.NormalSection B)
      (w : ModelData.Euclidean (m+m)), p.val = project B e he w →
    ∀ x, p.val x = 0 → ∀ c ∈ S.smoothStructure.val, x ∈ c.source →
    ∀ R K : ModelData.Euclidean m → ModelData.Euclidean (m+m),
    let t := (c x).val
    (∀ᶠ u in 𝓝 t, ContDiffAt ℝ (⊤ : ℕ∞) R u) →
    (∀ᶠ y in 𝓝 x, R (c y).val = (e.val (f y)).val) →
    ContDiffAt ℝ (⊤ : ℕ∞) K t → K t = 0 →
    (∀ᶠ u in 𝓝 t, w - K u ∈ Set.range (fderiv ℝ R u)) →
    letI := (normal B).topology
    let D := (normal B).bundle
    let J := zeroSign (m := m) (V := ModelData.Euclidean m) (W := ModelData.Euclidean (m+m))
      ((Pi.basisFun ℝ (Fin (m+m))).reindex finSumFinEquiv.symm)
      (Pi.basisFun ℝ (Fin m)) (fderiv ℝ R t).toLinearMap (fderiv ℝ K t).toLinearMap
    ((∃ i, x ∈ D.baseSet i ∧ ∃ d ∈ S.smoothStructure.val, x ∈ d.source ∧
      ∃ F : ModelData.Euclidean m → ModelData.Euclidean ((m+m)-m), ContDiffAt ℝ (⊤ : ℕ∞) F (d x).val ∧
        (fun y => F (d y).val) =ᶠ[𝓝 x] (fun y => (D.trivialization i ⟨y,p.val y⟩).2) ∧
        Function.Surjective (fderiv ℝ F (d x).val)) ↔ J ≠ 0) ∧
    (J ≠ 0 → HasZeroSign B o p x (γ (f x) * J))
end JointTopology.NormalIndex
