import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRecordAnnulus
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CDepth

noncomputable section

open Filter Set Metric D12Complex
open scoped ENNReal Function Topology YeChenExp

namespace Specs.YeChenExp.MMaxDepth

open Limits MCompactSetup MRecordAnnulus CReturnDef CAnnulusDef CNesting CDepthDef CRotation

/-- The objective used to center the larger-scale charts. -/
def depthObjective (D : Set ℂ) (x z : ℂ) : ℝ :=
  infDist z (frontier D) - dist z x / 2

/-- The zero section of the record annulus admits maximizing marks which are
deep in the disk coordinate and whose boundary distances separate the two scales.
The disk coordinate and periodic center are those used for the return rotations. -/
def recordMaxDepth_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} (d : CompactData c μ)
    (ultra : FreeUltrafilter) (p T : ℕ → ℕ),
    (∀ n, ConsecutiveBackwardRecords d (p n) (T n)) →
    Tendsto p (freeFilter ultra) atTop →
    ∃ (β σ : ℝ) (U V : ℕ → Set ℂ) (center z : ℕ → ℂ) (ψ φ : ℕ → ℂ → ℂ),
      0 ≤ β ∧ β ≤ 1 ∧ (σ = 1 ∨ σ = -1) ∧
      let q := fun n => T n - p n
      let f := Exp.f c
      let H := fun n => returnHeight (p n) (q n) 1 (1 + β)
      let Φ := fun n => annulusPhi f (recordChart d p n) (U n) (V n) (p n) (q n) 1 (1 + β)
      let D := fun n => annulusInnerDisk (Φ n) 0
      let R := fun n => infDist (z n) (frontier (D n))
      let e := fun n => ‖recordDisplacement d p n‖
      ReturnData ultra.1 f univ (recordChart d p) p q 1 (1 + β) ∧
      (∀ᶠ n in freeFilter ultra,
        d.x ∈ frontier (D n) ∧ frontier (D n) = annulusCrossSection (Φ n) 0 ∧
        center n ∈ D n ∧ (f^[p n]) (center n) = center n ∧
        BiholomorphicPair 𝔻 (D n) (ψ n) (φ n) ∧ φ n (center n) = 0) ∧
      (∀ᶠ n in freeFilter ultra,
        z n ∈ D n ∧ 0 < R n ∧ dist (z n) d.x ≤ 2 * R n ∧
        ∀ w ∈ closure (D n), depthObjective (D n) d.x w ≤ depthObjective (D n) d.x (z n)) ∧
      Tendsto R (freeFilter ultra) (𝓝 0) ∧
      (e =o[freeFilter ultra] R) ∧
      Tendsto H (freeFilter ultra) atTop ∧
      Tendsto (markedDepth D φ H z) (freeFilter ultra) (𝓝 ⊤) ∧
      ∀ b₀ > (0 : ℝ),
        (∀ᶠ n in freeFilter ultra, ∀ y, ENNReal.ofReal b₀ ≤ depth (D n) (φ n) (H n) y →
          (f^[p n]) y ∈ D n ∧ (f^[q n]) y ∈ D n) ∧
        ∀ ε > (0 : ℝ), ∀ᶠ n in freeFilter ultra, ∀ y,
          ENNReal.ofReal b₀ ≤ depth (D n) (φ n) (H n) y →
          H n * ‖φ n ((f^[p n]) y) - returnRotation (H n) σ 1 * φ n y‖ ≤ ε ∧
          H n * ‖φ n ((f^[q n]) y) - returnRotation (H n) σ (-(1 + β)) * φ n y‖ ≤ ε

end Specs.YeChenExp.MMaxDepth
