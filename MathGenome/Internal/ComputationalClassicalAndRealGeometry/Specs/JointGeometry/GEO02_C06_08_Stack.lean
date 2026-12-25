import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_CADDefs
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace JointGeometry.Specs.CADStack

open Set _root_.Specs.JointGeometry.GEO13_Cylinders
open scoped Topology

/-- The cylinder in last-coordinate notation. -/
def stackPartitionStatement : Prop :=
  ∀ {n : ℕ} {base : Cell ℝ n} (s : Stack base), IsConnected base.carrier →
    (∀ z : Fin (n + 1) → ℝ, Fin.init z ∈ base.carrier ↔
      ∃! i, z ∈ (stackCell s i).carrier) ∧
    ∀ i, Fin.init '' (stackCell s i).carrier = base.carrier ∧
      IsConnected (stackCell s i).carrier

def sectionParametrizationStatement : Prop :=
  ∀ {n : ℕ} {base : Cell ℝ n} (s : Stack base) (i : Fin s.count),
    ∃ e : base.carrier ≃ₜ (sectionCell s i).carrier,
      ∀ x, (e x).val = Fin.snoc x.val (s.cut i x)

def boundedBandParametrizationStatement : Prop :=
  ∀ {n : ℕ} {base : Cell ℝ n} (s : Stack base) (j : Fin (s.count + 1)) (hl : 0 < j.val) (hu : j.val < s.count),
    ∃ e : base.carrier × (Ioo (0 : ℝ) 1 : Set ℝ) ≃ₜ (bandCell s j).carrier,
      ∀ p, (e p).val = Fin.snoc p.1.val
        (s.cut ⟨j.val - 1, by omega⟩ p.1 +
         p.2.val * (s.cut ⟨j.val, hu⟩ p.1 - s.cut ⟨j.val - 1, by omega⟩ p.1))

def lowerBandParametrizationStatement : Prop :=
  ∀ {n : ℕ} {base : Cell ℝ n} (s : Stack base) (j : Fin (s.count + 1)) (_hj : j.val = 0) (hc : 0 < s.count),
    ∃ e : base.carrier × (Ioi (0 : ℝ) : Set ℝ) ≃ₜ (bandCell s j).carrier,
      ∀ p, (e p).val = Fin.snoc p.1.val (s.cut ⟨0, hc⟩ p.1 - p.2.val)

def upperBandParametrizationStatement : Prop :=
  ∀ {n : ℕ} {base : Cell ℝ n} (s : Stack base) (j : Fin (s.count + 1)) (hj : j.val = s.count) (hc : 0 < s.count),
    ∃ e : base.carrier × (Ioi (0 : ℝ) : Set ℝ) ≃ₜ (bandCell s j).carrier,
      ∀ p, (e p).val = Fin.snoc p.1.val (s.cut ⟨s.count - 1, by omega⟩ p.1 + p.2.val)

def emptyStackParametrizationStatement : Prop :=
  ∀ {n : ℕ} {base : Cell ℝ n} (s : Stack base) (_hc : s.count = 0) (j : Fin (s.count + 1)),
    ∃ e : base.carrier × ℝ ≃ₜ (bandCell s j).carrier,
      ∀ p, (e p).val = Fin.snoc p.1.val p.2

/-- The evaluation is continuous on the cylinder. Either it vanishes
throughout, or its zeros lie on sections with constant incidence. -/
def stackSignStatement : Prop :=
  ∀ {n : ℕ} {base : Cell ℝ n} (s : Stack base) (f : (Fin (n + 1) → ℝ) → ℝ), IsConnected base.carrier →
    ContinuousOn f (Fin.init ⁻¹' base.carrier) →
    ((∀ z : Fin (n + 1) → ℝ, Fin.init z ∈ base.carrier → f z = 0) ∨
      ((∀ (z : Fin (n + 1) → ℝ) (hz : Fin.init z ∈ base.carrier), f z = 0 →
        ∃ i, z (Fin.last n) = s.cut i ⟨Fin.init z, hz⟩) ∧
       ∀ i, (∀ x : base.carrier, f (Fin.snoc x.val (s.cut i x)) = 0) ∨
            (∀ x : base.carrier, f (Fin.snoc x.val (s.cut i x)) ≠ 0))) →
    ∀ i, ∀ z ∈ (stackCell s i).carrier, ∀ w ∈ (stackCell s i).carrier,
      SignType.sign (f z) = SignType.sign (f w)

end JointGeometry.Specs.CADStack
