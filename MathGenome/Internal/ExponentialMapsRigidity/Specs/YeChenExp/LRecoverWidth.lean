import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LMaximal
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CWidthDef

noncomputable section

open Filter Function Set D12Complex
open scoped ENNReal Topology

namespace Specs.YeChenExp.LRecoverWidth

open Limits Scales LReturns CPuzzleDef CHeightDef CWidthDef Base

/-- The orbit segment in the width recovery argument starts at the dilated mark. -/
abbrev returnStart (r : ℕ → ℝ) (a : ℂ) (n : ℕ) : ℂ := (r n : ℂ) * a

abbrev returnLagPoint (c : ℂ) (r : ℕ → ℝ) (a : ℂ) (d : ℕ → ℕ) (n i : ℕ) : ℂ :=
  lagPoint c (returnStart r a n) (d n) i

/-- The properties of the maximal return used in recovering the widths. -/
def RecoveryReturn (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ)
    (d : ℕ → ℕ) (a : ℂ) : Prop :=
  let A := returnComponent c U r d a
  PositiveTime U d ∧ a ∈ identityConvergenceSet c U r d ∧
  (∀ s : ℕ → ℕ, PositiveTime U s → (∀ᶠ n in freeFilter U, s n ≤ d n) →
    a ∈ identityConvergenceSet c U r s → returnComponent c U r s a = A) ∧
  (∀ K : Set ℂ, IsCompact K → K ⊆ A →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in freeFilter U, ∀ j ≤ d n, ∀ z ∈ K,
      ε ≤ ‖rescaledIterate c r (fun _ => j) n z‖)

def returnOrbitBounds_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {d : ℕ → ℕ} {a : ℂ},
    MRegime.MRegime c μ → PuzzleBoundary c Γ → IsScale U r → a ≠ 0 →
    RecoveryReturn c U r d a →
    Tendsto (fun n => returnLagPoint c r a d n 0 / (r n : ℂ)) (freeFilter U) (𝓝 a) ∧
    ∀ m : ℕ, ∃ ε H : ℝ, 0 < ε ∧ 0 < H ∧
      ∀ᶠ n in freeFilter U,
        returnLagPoint c r a d n 0 ∈ centralPiece c Γ m ∧
        PuzzleAdmissible c Γ (returnStart r a n) (d n) m ∧
        (∀ i, i ≤ d n → ε * r n ≤ ‖returnLagPoint c r a d n i‖) ∧
        (∀ i, 1 ≤ i → i ≤ d n →
          lagHeight c Γ (returnStart r a n) (d n) m i ≤ ENNReal.ofReal H)

def recoverReturnWidths_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {d s : ℕ → ℕ} {a : ℂ} (m : ℕ),
    MRegime.MRegime c μ → PuzzleBoundary c Γ → IsScale U r → a ≠ 0 →
    RecoveryReturn c U r d a →
    PositiveTime U s → (∀ᶠ n in freeFilter U, s n ≤ d n) →
    Tendsto (fun n => returnLagPoint c r a d n (s n) / (r n : ℂ))
      (freeFilter U) (𝓝 a) →
    a ∈ identityConvergenceSet c U r s →
    let A := returnComponent c U r d a
    let x := returnStart r a
    let y := returnLagPoint c r a d
    let ρ := fun i n => lagRadius c Γ (x n) (d n) m (i n)
    let W := fun i n => relativeWidth c Γ (x n) (d n) m (i n)
    let Q := fun n => ρ s n * ‖deriv ((Exp.f c)^[s n]) (y n (s n))‖ / ‖y n 0‖
    (∀ K : Set ℂ, IsCompact K → K ⊆ A → ∀ᶠ n in freeFilter U,
      (fun z : ℂ => (r n : ℂ) * z) '' K ⊆ lagPiece c Γ (x n) (d n) m (s n)) ∧
    Asymp (freeFilter U) (ρ s) r ∧
    Asymp (freeFilter U) Q (fun _ => 1) ∧
    (∀ᶠ n in freeFilter U, 0 < W s n) ∧
    Tendsto (fun n => Q n / W s n) (freeFilter U) (𝓝 2) ∧
    (∃ χ ψ : ℕ → ℂ → ℂ, ∃ X J : ℂ → ℂ,
      (∀ᶠ n in freeFilter U,
        IsLagRiemannPair c Γ (x n) (d n) m (s n) (χ n) (ψ n) ∧
        deriv (χ n) 0 = (ρ s n : ℂ)) ∧
      BiholomorphicPair unitDisk A X J ∧ X 0 = a ∧
      HolomorphicConvergesOn (freeFilter U) (fun _ => unitDisk) unitDisk
        (fun n z => χ n z / (r n : ℂ)) X) ∧
    Tendsto (fun n => ρ s n / r n) (freeFilter U) (𝓝 (Geometry.conformalRadius A a)) ∧
    Tendsto (fun n => W s n / W d n) (freeFilter U) (𝓝 1)

end Specs.YeChenExp.LRecoverWidth
