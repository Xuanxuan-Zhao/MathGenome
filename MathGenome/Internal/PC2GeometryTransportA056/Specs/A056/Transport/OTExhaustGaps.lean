import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTProfile

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Specs.A056.Transport.Gaps
open SineModel Profile

def gaps (L : ℝ) (C : Set ℝ) : Set (Set ℝ) :=
  connectedComponentIn (Icc 0 L \ C) '' (Icc 0 L \ C)

def remainder (L : ℝ) (S : Finset (Set ℝ)) := Icc 0 L \ ⋃ G ∈ S, G

def intervals (A : Set ℝ) : Prop :=
  ∃ T : Set (Set ℝ), T.Finite ∧ T.PairwiseDisjoint id ∧ ⋃₀ T = A ∧
    ∀ H ∈ T, ∃ a b : ℝ, a ≤ b ∧ H = Icc a b

def closureResult : Prop :=
  ∀ K N : ℝ, 0 < K → 1 < N → ∀ E : Set ℝ, MeasurableSet E → E ⊆ Icc 0 (length K N) →
    (∀ ε : ℝ, 0 < ε → neighborhood K N E ε = neighborhood K N (closure E) ε) ∧
    (m K N E < m K N (closure E) → content K N E = ∞)

def exhaustion : Prop :=
  ∀ K N : ℝ, 0 < K → 1 < N → ∀ E : Set ℝ, MeasurableSet E → E ⊆ Icc 0 (length K N) →
    let C := closure E
    let L := length K N
    let D := gaps L C
    C.Nonempty → m K N C = m K N E →
    D.Countable ∧ D.PairwiseDisjoint id ∧ ⋃₀ D = Icc 0 L \ C ∧
    (∀ G ∈ D, OrdConnected G ∧ ∃ U : Set ℝ, IsOpen U ∧ G = Icc 0 L ∩ U) ∧
    (∃ S : ℕ → Finset (Set ℝ), S 0 = ∅ ∧ Monotone S ∧
      (∀ k, (S k).card ≤ k ∧ ((S k).card = k ∨ ↑(S k) = D)) ∧
      (⋃ k, (S k : Set (Set ℝ))) = D ∧
      Antitone (fun k => remainder L (S k)) ∧ (⋂ k, remainder L (S k)) = C) ∧
    ∀ S : Finset (Set ℝ), ↑S ⊆ D →
      intervals (remainder L S) ∧
      (∑ G ∈ S, (ENNReal.ofReal (w K N (sInf G)) + ENNReal.ofReal (w K N (sSup G)))) ≤
        content K N E

end Specs.A056.Transport.Gaps
