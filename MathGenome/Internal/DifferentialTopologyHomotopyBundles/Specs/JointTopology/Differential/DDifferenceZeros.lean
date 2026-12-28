import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSectionGeneral
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DProperDouble
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace JointTopology.DifferenceData
open SmoothManifolds ModelData DoubleData Set Filter Topology
open scoped ContDiff RealInnerProductSpace
universe u
abbrev Ambient (m : ℕ) := EuclideanSpace ℝ (Fin (m+m))
variable {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  (S : Manifold m a M) (f s : M → Ambient m)

def difference (t : ℝ) (p : M × M) := f p.1 - f p.2 - t • s p.2

/-- Local expressions of the immersion and its orthogonal normal field.
At a zero, the derivative of the field is onto modulo the sheet tangent. -/
structure Sheet (x : M) where
  c : ModelChart m a M
  chart : c ∈ S.smoothStructure.val
  mem : x ∈ c.source
  g : Euclidean m → Ambient m
  h : Euclidean m → Ambient m
  smooth : ∀ᶠ z in 𝓝 (c x).val, ContDiffAt ℝ ∞ g z ∧ ContDiffAt ℝ ∞ h z
  expr : ∀ᶠ y in 𝓝 x, g (c y).val = f y ∧ h (c y).val = s y ∧
    ∀ v, ⟪fderiv ℝ g (c y).val v, s y⟫ = 0
  immersion : Function.Injective (fderiv ℝ g (c x).val)
  transverse : s x = 0 → ∀ z, ∃ v w,
    fderiv ℝ g (c x).val v + fderiv ℝ h (c x).val w = z

def Regular (F : M × M → Ambient m) (p : M × M) : Prop :=
  ∃ c ∈ S.smoothStructure.val, p.1 ∈ c.source ∧
  ∃ d ∈ S.smoothStructure.val, p.2 ∈ d.source ∧
  ∃ G : Euclidean m × Euclidean m → Ambient m,
    (fun q : M × M => G ((c q.1).val,(d q.2).val)) =ᶠ[𝓝 p] F ∧
    ContDiffAt ℝ ∞ G ((c p.1).val,(d p.2).val) ∧
    Function.Surjective (fderiv ℝ G ((c p.1).val,(d p.2).val))

def pairs (f : M → Ambient m) := {p : M × M | DoublePair f p.1 p.2}

def zerosType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold m a M) (f s : M → Ambient m),
    2 ≤ m → IsClosedManifold S → TripleFree f →
    ∀ C : ∀ x, Sheet S f s x,
    (∀ x y, DoublePair f x y → ∀ z, ∃ v w,
      fderiv ℝ (C x).g ((C x).c x).val v -
      fderiv ℝ (C y).g ((C y).c y).val w = z) →
    (pairs f).Finite ∧
    ∀ V : ↥(pairs f) → Set (M × M), (∀ i, V i ∈ 𝓝 i.val) →
    ∃ U : ↥(pairs f) → Set (M × M),
      (∀ i, U i ∈ 𝓝 i.val ∧ U i ⊆ V i ∧ ∀ p ∈ U i, p.1 ≠ p.2) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (∀ i, ∃! p, p ∈ U i ∧ difference f s t p = 0) ∧
        (∀ p, difference f s t p = 0 →
          Regular S (difference f s t) p ∧
          ((p.1 = p.2 ∧ s p.2 = 0) ∨ ∃ i, p ∈ U i)) ∧
        ∀ y, difference f s t (y,y) = 0 ↔ s y = 0
end JointTopology.DifferenceData
