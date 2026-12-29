import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTProfileConcavity

open Set MeasureTheory
namespace Specs.A056.Transport.Profile
open SineModel

def J_interval : Prop :=
  ∀ K N : ℝ, 0 < K → 1 < N →
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      J K N (b - a) ≤ J K N a + J K N b

def J_sum : Prop :=
  ∀ K N : ℝ, 0 < K → 1 < N →
    ∀ {ι : Type} (s : Finset ι) (v : ι → ℝ),
      (∀ i ∈ s, 0 ≤ v i) → (∑ i ∈ s, v i) ≤ 1 →
      J K N (∑ i ∈ s, v i) ≤ ∑ i ∈ s, J K N (v i)

def mass_Icc : Prop :=
  ∀ K N : ℝ, 0 < K → 1 < N →
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ length K N →
      (m K N).real (Icc x y) = F K N y - F K N x

-- Each component has two endpoint terms even when they coincide.
-- The terms for outward sides at 0 and L vanish by the sine model.
def finiteGaps : Prop :=
  ∀ K N : ℝ, 0 < K → 1 < N →
    ∀ {ι : Type} (s : Finset ι) (x y : ι → ℝ),
      (∀ i ∈ s, 0 ≤ x i ∧ x i ≤ y i ∧ y i ≤ length K N) →
      (s : Set ι).PairwiseDisjoint (fun i => Icc (x i) (y i)) →
      J K N ((m K N).real (⋃ i ∈ s, Icc (x i) (y i))) ≤
        ∑ i ∈ s, (w K N (x i) + w K N (y i))

end Specs.A056.Transport.Profile
