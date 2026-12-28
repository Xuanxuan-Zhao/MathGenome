import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCellPair

noncomputable section
namespace JointTopology.SlabHomology
open SmoothManifolds ModelData MorseData HandleData Filter Topology Set
open CategoryTheory.Limits P202Specs.RelativeSingularChains
universe u v

def regionPair {M : Type v} [TopologicalSpace M] (A B : Set M) : Pair.{v} :=
  ⟨TopCat.of B, Subtype.val ⁻¹' A⟩

def criticalType : Prop :=
  ∀ (K : Type u) [Field K] {n k : ℕ} {a : ModelKind} {M : Type v} [TopologicalSpace M]
    (S : Manifold n a M) (f : M → ℝ) (p : M) (d : ℝ),
    IsSmoothReal S f → IsNondegenerateCritical S f p → HasIndex S f p k → 0 < d →
    IsCompact (slab f (f p - d) (f p + d)) →
    (∀ z ∈ slab f (f p - d) (f p + d), z ∉ boundary S ∧ (IsCritical S f z → z = p)) →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < d ∧
      (IsCompact (sublevel f (f p - ε)) → ∀ j : ℕ,
        let H := relativeHomology K K
          (regionPair (sublevel f (f p - ε)) (sublevel f (f p + ε))) (j : ℤ)
        (j = k → Nonempty (H ≃ₗ[K] K)) ∧ (j ≠ k → IsZero H))

def regularClaim (K : Type u) [Field K] {n : ℕ} {k : ModelKind} {M : Type v}
    [TopologicalSpace M] (S : Manifold n k M) (f : M → ℝ) (a b : ℝ) : Prop :=
  a < b → IsSmoothReal S f → IsCompact (slab f a b) →
  (∀ p ∈ slab f a b, ¬ IsCritical S f p) → ∀ j : ℕ,
    IsZero (relativeHomology K K (regionPair (sublevel f a) (sublevel f b)) (j : ℤ))

def interiorType : Prop :=
  ∀ (K : Type u) [Field K] {n : ℕ} {k : ModelKind} {M : Type v} [TopologicalSpace M]
    (S : Manifold n k M) (f : M → ℝ) (a b : ℝ),
    Disjoint (slab f a b) (boundary S) → regularClaim K S f a b

def cobordismType : Prop :=
  ∀ (K : Type u) [Field K] {n : ℕ} {A B : Closed.{v} n} (C : Cobordism A B)
    (h : C.W.X → ℝ) (l r : ℝ), RegularSlab.EndCondition C h l r →
      regularClaim K C.W.smooth h l r

end JointTopology.SlabHomology
