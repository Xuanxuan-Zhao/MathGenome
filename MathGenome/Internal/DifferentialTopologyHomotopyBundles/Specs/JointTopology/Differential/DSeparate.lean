import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMorseOpen

namespace JointTopology.Separation
open SmoothManifolds ModelData MorseData MorseOpen Filter Topology Set
noncomputable section
universe u
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]

/-- Compact-open topology on every order of scalar chart derivative,
including values (order zero). -/
def scalarSmoothTopology (S : Manifold n a M) : TopologicalSpace (Functions S) :=
  TopologicalSpace.generateFrom {B |
    ∃ c ∈ S.smoothStructure.val, ∃ K : Set M, IsCompact K ∧ K ⊆ c.source ∧
    ∃ j : ℕ, ∃ V : Set (M × (Euclidean n [×j]→L[ℝ] ℝ)), IsOpen V ∧
      B = {f | ∀ x ∈ K, ∃ g, IsChartExtension S f.val x c g ∧
        (x, iteratedFDeriv ℝ j g (c x).val) ∈ V}}

abbrev Points (S : Manifold n a M) (f : Functions S) := {x // IsCritical S f.val x}

/-- Local equality up to translation preserves the differential on a whole neighborhood. -/
def Shift (S : Manifold n a M) (f : Functions S) (U : Points S f → Set M)
    (t : Points S f → ℝ) (g : Functions S) : Prop :=
  IsMorse S g.val ∧ tsupport (fun x => g.val x - f.val x) ⊆ ⋃ i, U i ∧
  (∀ i : Points S f, ∀ᶠ x in 𝓝 i.val, g.val x = f.val x + t i) ∧
  (∀ x, IsCritical S g.val x ↔ IsCritical S f.val x) ∧
  (∀ x k, HasIndex S g.val x k ↔ HasIndex S f.val x k)

def separateType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : Manifold n a M) (f : Functions S), IsMorse S f.val →
    (∀ x, IsCritical S f.val x → x ∉ boundary S) →
    ∀ U : Points S f → Set M, (∀ i, U i ∈ 𝓝 i.val) →
    Pairwise (fun i j => Disjoint (U i) (U j)) →
    ∀ W ∈ @nhds _ (scalarSmoothTopology S) f,
      (∀ᶠ t : Points S f → ℝ in 𝓝 0, ∃ g ∈ W, Shift S f U t g) ∧
      ∃ t, ∃ g ∈ W, Shift S f U t g ∧ InjOn g.val {x | IsCritical S g.val x}
end
end JointTopology.Separation
