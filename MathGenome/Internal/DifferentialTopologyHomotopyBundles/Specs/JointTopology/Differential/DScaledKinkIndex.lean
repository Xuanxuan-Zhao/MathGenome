import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DKinkZeros

noncomputable section
namespace JointTopology.NormalIndex
open Filter Kink
open scoped Topology ContDiff

/-- Smoothness at the center is smoothness of the germ, as in the
straightening chart. The orientation factor is uniform on the patch. -/
def scaledKinkIndexType : Prop :=
  ∀ {m : ℕ} [NeZero m], 2 ≤ m → ∀ (z : X m) (G : X m → X (m+m)),
    (∀ᶠ u in 𝓝 z, ContDiffAt ℝ ∞ G u) →
    ∀ L : X m →L[ℝ] X (m+m),
    let H := fun q : X m × X m => G (z + q.1) + L q.2
    let w := L (Pi.single 0 1)
    (fderiv ℝ H 0).IsInvertible →
    ∃ V ∈ 𝓝 (0 : X m × X m), ∃ β : ℝ, (β = 1 ∨ β = -1) ∧
      ∀ (θ : ℝ → ℝ) (b : X m), model θ 3 b → normalModel θ 3 b →
      ∀ d : ℝ, 0 < d → ∀ r : ℝ, r^2 = rootSq →
      let x := axis m r
      d • F θ 3 b x ∈ V →
      let R := fun u : X m => H (d • F θ 3 b (d⁻¹ • (u-z)))
      let t := z + d • x
      ∃ K : X m → X (m+m), (∀ᶠ u in 𝓝 t, ContDiffAt ℝ ∞ K u) ∧ K t = 0 ∧
        (∀ᶠ u in 𝓝 t, w - K u ∈ Set.range (fderiv ℝ R u)) ∧
        let J := DoubleData.zeroSign
          ((Pi.basisFun ℝ (Fin (m+m))).reindex finSumFinEquiv.symm)
          (Pi.basisFun ℝ (Fin m)) (fderiv ℝ R t).toLinearMap (fderiv ℝ K t).toLinearMap
        J ≠ 0 ∧ J = β * indexE θ 3 b x
end JointTopology.NormalIndex
