import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPropagate
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Limits

open Filter Function Set
open scoped Topology

namespace Specs.YeChenExp.CForward

/-- Corollary 3.4. The forward return identifies the branch at lag `h` on a
fixed fraction of the original disk, with propagation on its half disk. -/
def identify_forward_return_type : Prop :=
  ∀ {ι : Type} (l : Filter ι) (P : ι → ℂ → ℂ) (x₀ : ι → ℂ) (r : ι → ℝ)
    (I D h : ι → ℕ) (branch : ι → ℕ → ℂ → ℂ),
    let rescale := fun (i : ι) (f : ℂ → ℂ) (z : ℂ) =>
      (f (x₀ i + (r i : ℂ) * z) - x₀ i) / (r i : ℂ)
    (∀ᶠ i in l, CHistoryDef.IsNormalizedInverseHistory (P i) (x₀ i) (r i)
        (I i + D i) (branch i) ∧
      (∀ j ≤ I i, branch i (j + D i) =ᶠ[𝓝 (x₀ i)] branch i j ∘ branch i (D i)) ∧
      1 ≤ h i ∧ h i ≤ D i ∧ h i ≤ I i) →
    Limits.CompactConvergesOn l (fun _ => Base.unitDisk) Base.unitDisk
      (fun i => rescale i (branch i (D i))) id →
    Limits.CompactConvergesOn l (fun _ => Base.unitDisk) Base.unitDisk
      (fun i => rescale i ((P i)^[h i])) id →
    TendstoUniformlyOn (fun i => rescale i (branch i (h i))) id l (Base.disk 0 (1 / 8)) ∧
    ∀ᶠ i in l,
      let B := Base.disk (x₀ i) (r i / 8)
      let Q := (P i)^[h i]
      let J := branch i (h i)
      LeftInvOn J Q B ∧ RightInvOn J Q B ∧
      (∀ z ∈ B, ‖J z - z‖ ≤ (r i / 8) / 100 ∧
        ‖branch i (D i) z - z‖ ≤ (r i / 8) / 100) ∧
      ∀ j ≤ I i + D i - h i,
        EqOn (branch i (j + h i)) (branch i j ∘ J) (Base.disk (x₀ i) ((r i / 8) / 2))

end Specs.YeChenExp.CForward
