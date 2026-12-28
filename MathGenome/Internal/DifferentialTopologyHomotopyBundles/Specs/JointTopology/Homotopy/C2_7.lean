import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSeparate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HRel

noncomputable section
open Set JointTopology.Homotopy.HRel.Spec
universe u
namespace JointTopology.RelativeCWAttachment
variable {X : Type u} [TopologicalSpace X] {A : Set X} (R : RelativeCWAttachment X A)

/-- In the combined attachment X over A, W indexes the single layer,
and its complement indexes the other summand. -/
def excisionMap (W : Set R.Label) (a : A) (n : ℕ) :
    relativePi n ((Subtype.val : R.part W → X) ⁻¹' A)
      ⟨⟨a.val, Or.inl a.property⟩, a.property⟩ →
    relativePi n (R.part Wᶜ) ⟨a.val, Or.inl a.property⟩ :=
  induced n (⟨Subtype.val, continuous_subtype_val⟩ : C(R.part W, X))
    (fun _ h => Or.inl h) rfl

/-- TOP04-2.7. The argument allows an arbitrary base with a chosen point.
Stability on both sides means each family attaches within its own summand.
The relative degree is n+1. -/
def cellularExcisionSpec : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {A : Set X} (R : RelativeCWAttachment X A)
    (W : Set R.Label) (a : A) (m k : ℕ), 2 ≤ m → 2 ≤ k →
    R.stable W → R.stable Wᶜ →
    (∀ b ∈ W, b.1 = m) → (∀ c ∉ W, k ≤ c.1) →
    ∀ n : ℕ, (n + 1 ≤ m + k - 2 → Function.Surjective (R.excisionMap W a n)) ∧
      (n + 1 < m + k - 2 → Function.Injective (R.excisionMap W a n))

end JointTopology.RelativeCWAttachment

namespace JointTopology.StagedAttachment
variable {X : Type u} [TopologicalSpace X] {A : Set X} (R : StagedAttachment X A)

/-- In the combined attachment X over A, W indexes the single layer,
and its complement indexes the other summand. -/
def excisionMap (W : Set R.Label) (a : A) (n : ℕ) :
    relativePi n ((Subtype.val : R.part W → X) ⁻¹' A)
      ⟨⟨a.val, Or.inl a.property⟩, a.property⟩ →
    relativePi n (R.part Wᶜ) ⟨a.val, Or.inl a.property⟩ :=
  induced n (⟨Subtype.val, continuous_subtype_val⟩ : C(R.part W, X))
    (fun _ h => Or.inl h) rfl

/-- TOP04-2.7. The argument allows an arbitrary base with a chosen point.
W attaches directly to A. The other summand can use arbitrary stages.
The relative degree is n+1. -/
def cellularExcisionSpec : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {A : Set X} (R : StagedAttachment X A)
    (W : Set R.Label) (a : A) (m k : ℕ), 2 ≤ m → 2 ≤ k →
    (∀ b ∈ W, ∀ x, R.chart b (P202.Cellular.boundaryInclusion _ x) ∈ A) → R.stable Wᶜ →
    (∀ b ∈ W, R.dim b = m) → (∀ c ∉ W, k ≤ R.dim c) →
    ∀ n : ℕ, (n + 1 ≤ m + k - 2 → Function.Surjective (R.excisionMap W a n)) ∧
      (n + 1 < m + k - 2 → Function.Injective (R.excisionMap W a n))

end JointTopology.StagedAttachment
