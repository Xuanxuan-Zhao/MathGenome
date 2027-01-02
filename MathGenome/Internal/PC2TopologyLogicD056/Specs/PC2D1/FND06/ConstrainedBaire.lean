import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.SmoothEnvelope

namespace PC2D1.FND06.ConstrainedBaire
open EffectiveBases SmoothEnvelope FND05 SequenceTrees Lightface Filter
open scoped Topology
noncomputable section

/-- Records can be copied at a split. Every infinite line of descent has
a common ordinary limit for all choices of points in the successive responses. -/
structure Fusion (z : Base) (s : Set Baire) (k : ℕ) where
  State : ℕ → Type
  start : State 0
  region : {n : ℕ} → State n → Set (Power s k)
  initial : region start = Set.univ
  isBasic : ∀ {n} (a : State n), basic z (region a)
  step : {n : ℕ} → State n → State (n+1) → Prop
  refineAt : ∀ {n} (a : State n) (B : Set (Power s k)), basic z B →
    ∀ x ∈ region a ∩ B, ∃ b : State (n+1), step a b ∧ x ∈ region b ∧ region b ⊆ region a ∩ B
  small : ∀ {n} (a : State n) (x y : Power s k), x ∈ region a → y ∈ region a →
    ∀ i j, j < n → (x i).val j = (y i).val j
  limit : ∀ a : ∀ n, State n, (∀ n, step (a n) (a (n+1))) →
    ∃ x, (∀ n, x ∈ region (a n)) ∧
      ∀ y : ℕ → Power s k, (∀ n, y n ∈ region (a n)) → Tendsto y atTop (𝓝 x)

variable {ι : Type} {s : Set Baire}
abbrev Blocks (s : Set Baire) (k : ι → ℕ) := ∀ i, Power s (k i)
abbrev Slot (k : ι → ℕ) := Σ i, Fin (k i)
def blockTopology (z : Base) (s : Set Baire) (k : ι → ℕ) : TopologicalSpace (Blocks s k) :=
  Pi.topologicalSpace (t₂ := fun i => tau z s (k i))
def atSlot {k : ι → ℕ} (x : Blocks s k) (a : Slot k) : Point s := fun _ => x a.1 a.2
def constrained (z : Base) (E : Setoid (Point s)) (k : ι → ℕ) (D : Set (Slot k)) :
    Set (Blocks s k) := {x | ∀ a ∈ D, ∀ b ∈ D, envelope z E (atSlot x a) (atSlot x b)}

namespace Expected
def fusion : Prop := ∀ {s : Set Baire} (z : Base), domain z s → ∀ k, Nonempty (Fusion z s k)
def baire : Prop :=
  ∀ {s : Set Baire} (z : Base) (E : Setoid (Point s)), domain z s → basic z (pairs E.r) →
    ∀ {ι : Type} [Finite ι] (k : ι → ℕ) (D : Set (Slot k)),
      @BaireSpace (constrained z E k D)
        (TopologicalSpace.induced Subtype.val (blockTopology z s k))
end Expected
end
end PC2D1.FND06.ConstrainedBaire
