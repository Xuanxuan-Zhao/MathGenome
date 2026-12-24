import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCompactSetup
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CAnnulus
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.COverlap

noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace Specs.YeChenExp.MRecordAnnulus

open Limits MCompactSetup CReturnDef CAnnulusDef CNesting COverlap

/-- The distance of the marked point from its (j)-th backward iterate. -/
def backwardDistance {c : ℂ} {μ : ℂ → ℂ} (d : CompactData c μ) (j : ℕ) : ℝ :=
  ‖(d.g^[j]) d.x - d.x‖

/-- A strict record compares with positive times only. -/
def StrictBackwardRecord {c : ℂ} {μ : ℂ → ℂ} (d : CompactData c μ) (p : ℕ) : Prop :=
  0 < p ∧ ∀ j : ℕ, 0 < j → j < p → backwardDistance d p < backwardDistance d j

def ConsecutiveBackwardRecords {c : ℂ} {μ : ℂ → ℂ} (d : CompactData c μ)
    (p T : ℕ) : Prop :=
  StrictBackwardRecord d p ∧ StrictBackwardRecord d T ∧ p < T ∧
    ∀ j : ℕ, p < j → j < T → ¬ StrictBackwardRecord d j

/-- The record scale and its quarter-turn to the forward annulus chart. -/
def recordDisplacement {c : ℂ} {μ : ℂ → ℂ} (d : CompactData c μ) (p : ℕ → ℕ)
    (n : ℕ) : ℂ :=
  (d.g^[p n]) d.x - d.x

def recordChart {c : ℂ} {μ : ℂ → ℂ} (d : CompactData c μ) (p : ℕ → ℕ)
    (n : ℕ) (Z : ℂ) : ℂ :=
  d.x + (recordDisplacement d p n * Complex.I) * Z

def backward_records_unbounded_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} (d : CompactData c μ) (N : ℕ),
    ∃ p > N, StrictBackwardRecord d p

/-- The two marked translations, the intermediate overlap test and the
resulting two-return data on every open strip. -/
def record_return_data_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} (d : CompactData c μ)
    (ultra : FreeUltrafilter) (p T : ℕ → ℕ),
    (∀ n, ConsecutiveBackwardRecords d (p n) (T n)) →
    Tendsto p (freeFilter ultra) atTop →
    ∃ (s : Rescaling ultra) (β : ℝ), s.eta = recordDisplacement d p ∧
      0 ≤ β ∧ β ≤ 1 ∧
      HasAffineLimit d s (fun n => (p n : ℤ)) 1 1 ∧
      HasAffineLimit d s (fun n => (T n : ℤ)) 1 (-(β : ℂ)) ∧
      let M := fun (t : ℕ → ℕ) n =>
        affineReturn (Exp.f c) d.x (recordDisplacement d p n * Complex.I) (t n)
      let L := fun t θ => TendstoLocallyUniformly (M t) (vertical θ) (freeFilter ultra)
      L p 1 ∧ L T (-β) ∧
      (∀ (t : ℕ → ℕ) (Z : ℕ → ℂ),
        (∀ᶠ n in freeFilter ultra, 0 < t n ∧ t n < T n) →
        (∃ R : ℝ, ∀ᶠ n in freeFilter ultra, ‖Z n‖ ≤ R ∧ ‖M t n (Z n)‖ ≤ R) →
        ∃ θ : ℝ, 1 ≤ |θ| ∧ L t θ) ∧
      ∀ I : Set ℝ, IsOpen I → I.Nonempty → OrdConnected I →
        ReturnData ultra.1 (Exp.f c) I (recordChart d p) p (fun n => T n - p n) 1 (1 + β)

/-- The record annulus and its marked bounded side. The two inclusions test
local convergence to the inward half-plane on compact sets off its edge. -/
def record_annulus_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} (d : CompactData c μ)
    (ultra : FreeUltrafilter) (p T : ℕ → ℕ),
    (∀ n, ConsecutiveBackwardRecords d (p n) (T n)) →
    Tendsto p (freeFilter ultra) atTop →
    ∀ α γ : ℝ, α < 0 → 0 < γ →
    ∃ (β σ : ℝ) (U V : ℕ → Set ℂ),
      0 ≤ β ∧ β ≤ 1 ∧ (σ = 1 ∨ σ = -1) ∧
      let q := fun n => T n - p n
      let Φ := fun n => annulusPhi (Exp.f c) (recordChart d p n) (U n) (V n)
        (p n) (q n) 1 (1 + β)
      let D := fun n => annulusInnerDisk (Φ n) 0
      (∀ C : ℝ, 0 < C → ∀ᶠ n in freeFilter ultra,
        ∀ u : ℕ, (u : ℝ) ≤ C * (T n : ℝ) →
          AnnulusNestingOn (Φ n) ((Exp.f c)^[u]) α γ σ) ∧
      (∀ᶠ n in freeFilter ultra,
        d.x ∈ frontier (D n) ∧ frontier (D n) = annulusCrossSection (Φ n) 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in freeFilter ultra,
        ∀ z ∈ closure (D n), infDist z d.K < ε) ∧
      ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ n in freeFilter ultra,
        ∀ Z ∈ closedBall (0 : ℂ) R,
          (ε ≤ σ * Z.re → recordChart d p n Z ∈ D n) ∧
          (σ * Z.re ≤ -ε → recordChart d p n Z ∉ closure (D n))

end Specs.YeChenExp.MRecordAnnulus
