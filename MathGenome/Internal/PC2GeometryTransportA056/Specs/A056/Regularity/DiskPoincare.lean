import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.DiskSobolevData
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.SlabPoincare
import Mathlib.MeasureTheory.Integral.Average

noncomputable section
open MeasureTheory P102.U4 P102.U4.SlabPoincareData
namespace A056.DiskPoincareSpec

def weakRows : Prop :=
  ∀ {m q : ℕ} (D : Disk m) (u : D.Pair q), u ∈ D.W12 q ↔
    ∀ j : Fin q, ∃ v : Sobolev ℝ ⟨D.domain, Metric.isOpen_ball⟩ 1 2,
      sobolevUnderlying v =ᵐ[D.measure] (fun x => u.fst x j) ∧
      sobolevGradient v =ᵐ[D.measure] (fun x => WithLp.toLp 2 (fun i => u.snd x i j))

def tupleNorm : Prop :=
  ∀ {m : ℕ} (D : Disk m) (v : Sobolev ℝ ⟨D.domain, Metric.isOpen_ball⟩ 1 2),
    let H := Real.sqrt (‖sobolevUnderlying v‖ ^ 2 + ‖sobolevGradient v‖ ^ 2)
    H ≤ ‖v‖ ∧ ‖v‖ ≤ (1 + (m : ℝ)) * H

def meanPoincare : Prop :=
  ∀ {m q : ℕ} (D : Disk m) (u : D.Pair q), u ∈ D.W12 q →
    (eLpNorm (fun x => u.fst x - ⨍ y, u.fst y ∂D.measure) 2 D.measure).toReal ≤
      (2 : ℝ) ^ (m + 2) * D.radius * ‖u.snd‖

def zeroPoincare : Prop :=
  ∀ {m q : ℕ} (D : Disk m) (u : D.Pair q), u ∈ D.W012 q →
    ‖u.fst‖ ≤ 2 * D.radius * ‖u.snd‖

end A056.DiskPoincareSpec
