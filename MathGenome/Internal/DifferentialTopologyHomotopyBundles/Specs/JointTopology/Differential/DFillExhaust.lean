import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Morse

namespace JointTopology.Fill
open SmoothManifolds ModelData MorseData Set Filter Topology
universe u
variable {M : Type u} [TopologicalSpace M]

def exteriors (K : Set M) : Set (Set M) :=
  connectedComponentIn Kᶜ '' Kᶜ

def fill (K : Set M) : Set M :=
  K ∪ ⋃ C ∈ {C ∈ exteriors K | IsCompact (closure C)}, closure C

def escapes (K : Set M) : Prop :=
  ∀ C ∈ exteriors K, ¬ IsCompact (closure C)

/-- At every frontier point the domain is locally the closed side of the
same smooth regular level. This is the defining function description of
a smooth codimension zero submanifold with boundary. -/
def regularSide {m : ℕ} {a : ModelKind} (S : Manifold m a M)
    (f : M → ℝ) (t : ℝ) (K : Set M) : Prop :=
  IsSmoothReal S f ∧ (∀ p ∈ level f t, ¬ IsCritical S f p) ∧
    ∀ p ∈ frontier K, f p = t ∧ K =ᶠ[𝓝 p] sublevel f t

def fillingType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : Manifold m a M), IsBoundaryless S →
    ∀ f : M → ℝ, IsSmoothReal S f → (∀ t, IsCompact (sublevel f t)) →
    ∀ t, (∀ p ∈ level f t, ¬ IsCritical S f p) → (sublevel f t).Nonempty →
    (exteriors (sublevel f t)).Finite ∧ IsCompact (fill (sublevel f t)) ∧
    escapes (fill (sublevel f t)) ∧ regularSide S f t (fill (sublevel f t))

def sequenceType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : Manifold m a M), IsBoundaryless S → 2 ≤ m → ¬ IsCompact (univ : Set M) →
    ∃ (f : M → ℝ) (t : ℕ → ℝ) (K : ℕ → Set M),
      IsMorse S f ∧ BddBelow (range f) ∧ (∀ r, IsCompact (sublevel f r)) ∧
      K 0 = ∅ ∧ (∀ x, ∃ j, x ∈ interior (K j)) ∧
      ∀ j, IsCompact (K j) ∧ escapes (K j) ∧
        K j ⊆ interior (sublevel f (t j)) ∧ sublevel f (t j) ⊆ K (j+1) ∧
        K j ⊆ interior (K (j+1)) ∧ K (j+1) = fill (sublevel f (t j)) ∧
        regularSide S f (t j) (K (j+1)) ∧
        ∀ x ∈ K (j+1) \ interior (K j),
          (connectedComponentIn (K (j+1) \ interior (K j)) x ∩ frontier (K (j+1))).Nonempty

end JointTopology.Fill
