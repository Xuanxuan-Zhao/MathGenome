import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.ProductTests

noncomputable section
open TopologicalSpace P102.U4
open scoped ContDiff Topology
namespace JointAnalysis.AN07

/-- Open coordinate cube. The ordinary function space carries the maximum norm. -/
def coordCube {d : ℕ} (x : Space d) (r : ℝ) : Set (Space d) :=
  (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹' Metric.ball x.ofLp r

structure CubePartition {d : ℕ} (U : Opens (Space d)) (K : Set (Space d)) where
  centers : Finset (Space d)
  inner : ↥centers → ℝ
  outer : ↥centers → ℝ
  pos : ∀ i, 0 < inner i
  lt : ∀ i, inner i < outer i
  nested : ∀ i, closure (coordCube i.val (inner i)) ⊆ coordCube i.val (outer i)
  compact : ∀ i, IsCompact (closure (coordCube i.val (outer i)))
  inside : ∀ i, closure (coordCube i.val (outer i)) ⊆ (U : Set _)
  cover : K ⊆ ⋃ i : ↥centers, coordCube i.val (inner i)
  weight : ↥centers → Space d → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (weight i)
  nonneg : ∀ i x, 0 ≤ weight i x
  subordinate : ∀ i, tsupport (weight i) ⊆ coordCube i.val (inner i)
  unity : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∑ i, weight i y = 1

def Expected.BoxPartition : Prop :=
  ∀ (a b : ℕ) (𝕜 : Type) [RCLike 𝕜] (U : Opens (Space a)) (V : Opens (Space b))
    (h : TestSpace 𝕜 (productOpen U V)),
  ∃ (P : CubePartition U ((fun z => (splitCoords a b z).1) '' tsupport h))
    (Q : CubePartition V ((fun z => (splitCoords a b z).2) '' tsupport h))
    (t : ↥P.centers → ↥Q.centers → TestSpace 𝕜 (productOpen U V)),
    h = ∑ i, ∑ j, t i j ∧
    ∀ i j, (∀ z, t i j z =
      (P.weight i (splitCoords a b z).1 * Q.weight j (splitCoords a b z).2) • h z) ∧
      tsupport (t i j) ⊆ splitCoords a b ⁻¹'
        (coordCube i.val (P.inner i) ×ˢ coordCube j.val (Q.inner j))

end JointAnalysis.AN07
