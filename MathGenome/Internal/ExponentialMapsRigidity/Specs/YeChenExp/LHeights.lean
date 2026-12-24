import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CAnnulusDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CDepthDef
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Replacing the two slice lengths by their convergent values -/

open Filter Set
open scoped ENNReal Topology

namespace Specs.YeChenExp.LHeights

open CAnnulusDef CReturnDef CDepthDef

/-- The two parametrizations agree at each fractional height of each slice. -/
def annulusSliceMap_rescale_type : Prop :=
  ∀ {f chart : ℂ → ℂ} {U V : Set ℂ} {p q : ℕ} {a b a' b' : ℝ},
    0 < a → 0 < b → 0 < a' → 0 < b' →
    ∀ (j : ℤ) (x t : ℝ),
      annulusSliceMap f chart U V p q a' b' j x (t * annulusSliceHeight p q a' b' j) =
      annulusSliceMap f chart U V p q a b j x (t * annulusSliceHeight p q a b j)

/-- The cross section and the bounded side are independent of the positive lengths. -/
def annulusCrossSection_rescale_type : Prop :=
  ∀ {f chart : ℂ → ℂ} {U V : Set ℂ} {p q : ℕ} {a b a' b' : ℝ},
    0 < p → 0 < q → 0 < a → 0 < b → 0 < a' → 0 < b' →
    ∀ x : ℝ,
      let Φ := annulusPhi f chart U V p q a b
      let Φ' := annulusPhi f chart U V p q a' b'
      annulusCrossSection Φ' x = annulusCrossSection Φ x ∧
        annulusInnerDisk Φ' x = annulusInnerDisk Φ x

/-- Relative circumference error is bounded by the larger relative length error. -/
def returnHeight_relative_error_type : Prop :=
  ∀ {p q : ℕ} {a b a' b' : ℝ}, 0 < p → 0 < q → 0 < a → 0 < b →
    |returnHeight p q a' b' / returnHeight p q a b - 1| ≤
      max |a' / a - 1| |b' / b - 1|

universe u

/-- The limit is uniform in the positive times, which may vary with the index. -/
def returnHeight_ratio_tendsto_type : Prop :=
  ∀ {ι : Type u} {l : Filter ι} {p q : ι → ℕ} {a' b' : ι → ℝ} {a b : ℝ},
    (∀ᶠ i in l, 0 < p i ∧ 0 < q i) → 0 < a → 0 < b →
    Tendsto a' l (𝓝 a) → Tendsto b' l (𝓝 b) →
    Tendsto (fun i => returnHeight (p i) (q i) (a' i) (b' i) /
      returnHeight (p i) (q i) a b) l (𝓝 1)

/-- At a common disk coordinate, depths scale by the positive circumference ratio. -/
def depth_rescale_type : Prop :=
  ∀ {D : Set ℂ} {φ : ℂ → ℂ} {H H' : ℝ}, 0 < H → 0 < H' →
    ∀ z : ℂ, depth D φ H' z = ENNReal.ofReal (H' / H) * depth D φ H z

/-- A positive ratio tending to one preserves eventual boundedness and divergence
for arbitrary marked points, including the infinite depth at the common center. -/
def depth_rescale_asymptotics_type : Prop :=
  ∀ {ι : Type u} {l : Filter ι} {D : ι → Set ℂ} {φ : ι → ℂ → ℂ}
      {H H' : ι → ℝ} {z : ι → ℂ},
    (∀ᶠ i in l, 0 < H i ∧ 0 < H' i) →
    Tendsto (fun i => H' i / H i) l (𝓝 1) →
    let d := fun i => depth (D i) (φ i) (H i) (z i)
    let d' := fun i => depth (D i) (φ i) (H' i) (z i)
    ((∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ i in l, d' i ≤ C) ↔
      (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ i in l, d i ≤ C)) ∧
    (Tendsto d' l (𝓝 ∞) ↔ Tendsto d l (𝓝 ∞))

end Specs.YeChenExp.LHeights
