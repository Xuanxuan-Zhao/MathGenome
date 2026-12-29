import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTOUData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTACData
import Mathlib.Topology.MetricSpace.Lipschitz

namespace A056.OT.OUCouplingSpec

abbrev Law (n : ℕ) := Pp (E n) 2 (by norm_num)

def flowMoment : Prop :=
  ∀ {n : ℕ} (κ t : ℝ) (μ : Law n), HasFiniteMoment 2 (ouFlow κ t μ.law)

def contraction : Prop :=
  ∀ {n : ℕ} {κ t : ℝ}, 0 ≤ κ → 0 ≤ t → ∀ μ ν μ' ν' : Law n,
    μ'.law = ouFlow κ t μ.law → ν'.law = ouFlow κ t ν.law →
    Wp μ' ν' ≤ Real.exp (-κ * t) * Wp μ ν

def timeRegularity : Prop :=
  ∀ {n : ℕ} {κ : ℝ}, 0 ≤ κ → ∀ (μ : Law n) (f : ℝ → Law n),
    (∀ t, 0 ≤ t → (f t).law = ouFlow κ t μ.law) →
    ∀ [m : MetricSpace (Law n)], m.dist = Wp →
    (∀ a b : ℝ, 0 < a → a ≤ b → ∃ K, LipschitzOnWith K f (Set.Icc a b)) ∧
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → Transport.AC f a b

end A056.OT.OUCouplingSpec
